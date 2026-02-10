using System;
using System.Collections.Generic;
using System.Drawing;
using PowerLanguage;
using PowerLanguage.Function;
using ATCenterProxy.interop;
using PowerLanguage.Strategy;
using System.Security.Policy;
using System.Linq;
using PowerLanguage.Indicator;

namespace PowerLanguage.Strategy
{
    public class CustomTrade
    {
        public double EntryPrice { get; set; }
        public double StopLoss { get; set; }
        public double TargetPrice { get; set; }
        public double OnlyStopLoss { get; set; }
        public double OnlyTargetPrice { get; set; }
        public double Risk { get; set; }
        public double Reward { get; set; }
        public double RRR { get; set; }
        public bool IsLong { get; set; }
    }

    public class _M2_strategy : SignalObject
    {
        [Input] public double RiskPct { get; set; } = 0.005;
        [Input] public double MarginTicks { get; set; } = 1.0;
        [Input] public int Lookback { get; set; } = 70;

        private double _tickSize;

        private class Level
        {
            public int BarIdx;
            public double Low;
            public double High;
            public double Open;
            public double Close;
            public bool IsLong;
            public bool Tested;
            public DateTime Datetime;
            public int Hash;
            public bool FVGHigh, FVGLow;
            public bool TestedFVG;
        }

        private List<Level> _levels = new List<Level>();
        private int shorts = 0;
        private int longs = 0;
        private bool _shortPlaced;
        private bool _longPlaced;
        private bool _inTrade;
        private CustomTrade _actualTrade;

        private IOrderPriced _entryShort;
        private IOrderPriced _entryLong;

        const int MAX_POC_DAYS = 400;
        double[] POCPrice = new double[MAX_POC_DAYS];
        bool[] POCTested = new bool[MAX_POC_DAYS];
        DateTime[] POCDay = new DateTime[MAX_POC_DAYS];
        int PocCount = 0;

        ITrendLineObject[] POCLine = new ITrendLineObject[MAX_POC_DAYS];
        ITextObject[] POCLabel = new ITextObject[MAX_POC_DAYS];

        Dictionary<int, int> _tpo = new Dictionary<int, int>(4096);
        DateTime _sessDay = DateTime.MinValue;
        double _sessMin = double.PositiveInfinity;
        double _sessMax = double.NegativeInfinity;
        int _pocBin = -1;
        double _pocPrice = double.NaN;

        double _binSize;
        const int MAX_BINS = 40000;

        public _M2_strategy(object ctx) : base(ctx) { }

        protected override void Create()
        {
            _entryShort = OrderCreator.Limit(
                new SOrderParameters(Contracts.Default, "ShortM2", EOrderAction.SellShort)
            );
            _entryLong = OrderCreator.Limit(
                new SOrderParameters(Contracts.Default, "LongM2", EOrderAction.Buy)
            );
        }

        protected override void StartCalc()
        {
            Output.WriteLine("StartCalc");
            ExecInfo.MaxBarsBack = Lookback;
            _tickSize = Bars.Info.MinMove * Bars.Info.PriceScale;
            POC_Init();
        }

        protected override void CalcBar()
        {
            POC_SessionRotateIfNeeded();
            POC_FeedBar();
            POC_MarkTestedByThisBar();

            int bar = Bars.CurrentBar;
            Output.WriteLine("---------------------------------------------");
            Output.WriteLine($"Bar low: {Bars.Low[0]}  high: {Bars.High[0]}  time: " + Bars.TimeValue);
            if (bar < 2) return;

            for (int i = 1; i <= 6; i++)
            {
                double highI = Bars.High[i];
                double lowI = Bars.Low[i];
                double closeI = Bars.Close[i];
                double midI = lowI + (highI - lowI) * 0.5;

                if (closeI < midI && Bars.Low[0] > highI)
                {
                    string s = lowI.ToString() + highI.ToString() + "_LongM2_";
                    if (!_levels.Exists(x => x.Hash == s.GetHashCode()))
                    {
                        _levels.Add(new Level
                        {
                            BarIdx = i, Low = lowI, High = highI,
                            Open = Bars.Open[i], Close = closeI,
                            IsLong = true, Tested = false,
                            Datetime = Bars.Time[i],
                            FVGHigh = Bars.High[i] < Bars.Low[i+2],
                            Hash = s.GetHashCode()
                        });
                    }
                    break;
                }

                if (closeI > midI && Bars.High[0] < lowI)
                {
                    string s = lowI.ToString() + highI.ToString() + "_ShortM2_";
                    if (!_levels.Exists(x => x.Hash == s.GetHashCode()))
                    {
                        _levels.Add(new Level
                        {
                            BarIdx = i, Low = lowI, High = highI,
                            Open = Bars.Open[i], Close = closeI,
                            IsLong = false, Tested = false,
                            Datetime = Bars.Time[i],
                            FVGLow = Bars.High[i+2] < Bars.Low[i],
                            Hash = s.GetHashCode()
                        });
                    }
                    break;
                }
            }

            var lastUntestedShort = GetLastUntestedShort();
            if (lastUntestedShort != null && Bars.High[0] > lastUntestedShort.Low)
            {
                _levels.FirstOrDefault(s => s.Hash == lastUntestedShort.Hash).Tested = true;
            }

            var lastUntestedLong = GetLastUntestedLong();
            if (lastUntestedLong != null && Bars.Low[0] < lastUntestedLong.High)
            {
                _levels.FirstOrDefault(s => s.Hash == lastUntestedLong.Hash).Tested = true;
            }

            foreach (var level in _levels.Where(x => !x.Tested))
            {
                if (level.Datetime < Bars.Time[0].AddDays(-1))
                    level.Tested = true;
            }

            if (StrategyInfo.MarketPosition == 0 && _inTrade)
            {
                _inTrade = false;
                _actualTrade = null;
                _longPlaced = false;
                _shortPlaced = false;
            }

            if (StrategyInfo.MarketPosition != 0)
            {
                GenerateProfitTarget(_actualTrade.OnlyTargetPrice);
                GenerateStopLoss(_actualTrade.OnlyStopLoss);
                _inTrade = true;
            }
            else
            {
                if (_longPlaced)
                {
                    if (Bars.Low[0] <= _actualTrade.StopLoss)
                    {
                        _longPlaced = false;
                        _actualTrade = null;
                    }
                    else if (Bars.High[0] >= _actualTrade.TargetPrice)
                    {
                        _longPlaced = false;
                        _actualTrade = null;
                    }
                    else
                    {
                        _entryLong.Send(_actualTrade.EntryPrice);
                        GenerateProfitTarget(_actualTrade.OnlyTargetPrice);
                        GenerateStopLoss(_actualTrade.OnlyStopLoss);
                    }
                }
                else if (_shortPlaced)
                {
                    if (Bars.High[0] >= _actualTrade.StopLoss)
                    {
                        _shortPlaced = false;
                        _actualTrade = null;
                    }
                    else if (Bars.Low[0] <= _actualTrade.TargetPrice)
                    {
                        _shortPlaced = false;
                        _actualTrade = null;
                    }
                    else
                    {
                        _entryShort.Send(_actualTrade.EntryPrice);
                        GenerateProfitTarget(_actualTrade.OnlyTargetPrice);
                        GenerateStopLoss(_actualTrade.OnlyStopLoss);
                    }
                }
            }

            var lastLong = GetLastLong();
            var lastShort = GetLastShort();
            double o0 = Bars.Open[0];
            double c0 = Bars.Close[0];

            if (!_longPlaced && !_shortPlaced)
            {
                if (lastLong != null && o0 < lastLong.Low && c0 < lastLong.Low)
                {
                    var entryShortLevel = GetLastUntestedShort();
                    if (entryShortLevel != null && entryShortLevel.Low > lastLong.High)
                    {
                        PlaceShort(entryShortLevel);
                    }
                }
            }

            if (!_shortPlaced && !_longPlaced)
            {
                if (lastShort != null && o0 > lastShort.High && c0 > lastShort.High)
                {
                    var entryLongLevel = GetLastUntestedLong();
                    if (entryLongLevel != null && entryLongLevel.High < lastShort.Low)
                    {
                        PlaceLong(entryLongLevel);
                    }
                }
            }
        }

        private void PlaceShort(Level entryShortLevel)
        {
            var shortTrade = GetShortTrade(entryShortLevel);
            if (shortTrade == null) return;

            if (StrategyInfo.MarketPosition == 0 && !_shortPlaced)
            {
                _entryShort.Send(shortTrade.EntryPrice);
                GenerateProfitTarget(shortTrade.OnlyTargetPrice);
                GenerateStopLoss(shortTrade.OnlyStopLoss);
                _shortPlaced = true;
                _actualTrade = shortTrade;
                shorts++;
            }
            entryShortLevel.Tested = true;
        }

        private CustomTrade CalculateShortTrade(Level longTargetLevel, Level entryShortLevel)
        {
            double body = (entryShortLevel.High - entryShortLevel.Low);
            double entryPrice = entryShortLevel.Low - body * 0.05;
            double sl = entryShortLevel.High + body * 0.05;
            double tp = longTargetLevel.High + (longTargetLevel.High - longTargetLevel.Low) * 0.05;

            if (double.IsNaN(tp) || Math.Abs(tp - entryPrice) < 1e-8) return null;

            double risk = sl - entryPrice;
            double reward = entryPrice - tp;
            if (risk <= 0 || reward <= 0) return null;

            double rr = reward / risk;
            if (rr < 2.0) return null;

            return new CustomTrade
            {
                EntryPrice = entryPrice, StopLoss = sl, TargetPrice = tp,
                OnlyStopLoss = sl - entryPrice, OnlyTargetPrice = entryPrice - tp,
                Risk = risk, Reward = reward, RRR = rr, IsLong = false
            };
        }

        private CustomTrade CalculateLongTrade(Level shortTargetLevel, Level entryLongLevel)
        {
            double body = (entryLongLevel.High - entryLongLevel.Low);
            double entryPrice = entryLongLevel.High + body * 0.05;
            double sl = entryLongLevel.Low - body * 0.05;
            double tp = shortTargetLevel.Low - (shortTargetLevel.High - shortTargetLevel.Low) * 0.05;

            if (double.IsNaN(tp) || Math.Abs(tp - entryPrice) < 1e-8) return null;

            double risk = entryPrice - sl;
            double reward = tp - entryPrice;
            if (risk <= 0 || reward <= 0) return null;

            double rr = reward / risk;
            if (rr < 2.0) return null;

            return new CustomTrade
            {
                IsLong = true, EntryPrice = entryPrice, StopLoss = sl, TargetPrice = tp,
                OnlyStopLoss = entryPrice - sl, OnlyTargetPrice = tp - entryPrice,
                Risk = risk, Reward = reward, RRR = rr
            };
        }

        private void PlaceLong(Level entryLongLevel)
        {
            var longTrade = GetLongTrade(entryLongLevel);
            if (longTrade == null) return;

            if (StrategyInfo.MarketPosition == 0 && !_longPlaced)
            {
                _entryLong.Send(longTrade.EntryPrice);
                GenerateProfitTarget(longTrade.OnlyTargetPrice);
                GenerateStopLoss(longTrade.OnlyStopLoss);
                _longPlaced = true;
                _actualTrade = longTrade;
                longs++;
            }
            entryLongLevel.Tested = true;
        }

        private Level GetLastUntestedLong()
        {
            for (int i = _levels.Count - 1; i >= 0; i--)
                if (_levels[i].IsLong && !_levels[i].Tested) return _levels[i];
            return null;
        }

        private CustomTrade GetShortTrade(Level entryShortLevel)
        {
            for (int i = _levels.Count - 1; i >= 0; i--)
            {
                if (_levels[i].IsLong && !_levels[i].Tested && _levels[i].High < entryShortLevel.Low)
                {
                    var customTrade = CalculateShortTrade(_levels[i], entryShortLevel);
                    if (customTrade != null && customTrade.RRR > 2) return customTrade;
                }
            }
            return null;
        }

        private Level GetLastLong()
        {
            for (int i = _levels.Count - 1; i >= 0; i--)
                if (_levels[i].IsLong) return _levels[i];
            return null;
        }

        private Level GetLastUntestedShort()
        {
            for (int i = _levels.Count - 1; i >= 0; i--)
                if (!_levels[i].IsLong && !_levels[i].Tested) return _levels[i];
            return null;
        }

        private CustomTrade GetLongTrade(Level entryLongLevel)
        {
            for (int i = _levels.Count - 1; i >= 0; i--)
            {
                if (!_levels[i].IsLong && !_levels[i].Tested && _levels[i].Low > entryLongLevel.High)
                {
                    var customTrade = CalculateLongTrade(_levels[i], entryLongLevel);
                    if (customTrade != null && customTrade.RRR > 2) return customTrade;
                }
            }
            return null;
        }

        private Level GetLastShort()
        {
            for (int i = _levels.Count - 1; i >= 0; i--)
                if (!_levels[i].IsLong) return _levels[i];
            return null;
        }

        #region POC

        void POC_Init()
        {
            _binSize = Bars.Info.MinMove / Bars.Info.PriceScale;
            if (_binSize <= 0 || double.IsNaN(_binSize) || double.IsInfinity(_binSize))
                _binSize = 0.01;
            POC_ResetSession();
        }

        void POC_ResetSession()
        {
            _tpo.Clear();
            _sessMin = double.PositiveInfinity;
            _sessMax = double.NegativeInfinity;
            _pocBin = -1;
            _pocPrice = double.NaN;
        }

        void POC_SessionRotateIfNeeded()
        {
            var d = Bars.Time[0].Date;
            if (_sessDay == DateTime.MinValue) _sessDay = d;

            if (d != _sessDay)
            {
                if (_pocBin >= 0 && PocCount < MAX_POC_DAYS)
                {
                    double price = _sessMin + _pocBin * _binSize;
                    POCPrice[PocCount] = price;
                    POCTested[PocCount] = false;
                    POCDay[PocCount] = _sessDay;
                    PocCount++;

                    var y = price;
                    var t1 = new ChartPoint(_sessDay, y);
                    var t2 = new ChartPoint(_sessDay.AddDays(1), y);
                    var ln = DrwTrendLine.Create(t1, t2);
                    POCLine[PocCount - 1] = ln;
                    var lbl = DrwText.Create(t1, "POC");
                    POCLabel[PocCount - 1] = lbl;
                    ln.Color = Color.DeepSkyBlue;
                    lbl.Color = Color.DeepSkyBlue;
                }
                _sessDay = d;
                POC_ResetSession();
            }
        }

        void POC_FeedBar()
        {
            _sessMin = Math.Min(_sessMin, Bars.Low[0]);
            _sessMax = Math.Max(_sessMax, Bars.High[0]);

            double span = _sessMax - _sessMin;
            if (span > 0 && span / _binSize > MAX_BINS)
            {
                double mult = Math.Ceiling((span / _binSize) / MAX_BINS);
                _binSize *= mult;
                _tpo.Clear();
                _pocBin = -1;
                _pocPrice = double.NaN;
            }

            int startBin = (int)Math.Floor((Bars.Low[0] - _sessMin) / _binSize);
            int endBin = (int)Math.Ceiling((Bars.High[0] - _sessMin) / _binSize);
            if (startBin < 0) startBin = 0;
            if (endBin > MAX_BINS) endBin = MAX_BINS;

            for (int bin = startBin; bin <= endBin; bin++)
            {
                if (_tpo.TryGetValue(bin, out int cnt)) _tpo[bin] = cnt + 1;
                else _tpo[bin] = 1;

                int pocCnt = (_pocBin >= 0 && _tpo.TryGetValue(_pocBin, out var c)) ? c : -1;
                if (_tpo[bin] > pocCnt)
                {
                    _pocBin = bin;
                    _pocPrice = _sessMin + _pocBin * _binSize;
                }
            }
        }

        void POC_MarkTestedByThisBar()
        {
            double lo = Bars.Low[0], hi = Bars.High[0];
            for (int i = 0; i < PocCount; i++)
            {
                if (!POCTested[i])
                {
                    double p = POCPrice[i];
                    if (p >= lo && p <= hi)
                    {
                        POCTested[i] = true;
                        var ln = POCLine[i];
                        if (ln != null) ln.Color = Color.Gray;
                        var chk = DrwText.Create(new ChartPoint(Bars.Time[0], POCPrice[i]), "✓");
                        chk.Color = Color.Gray;
                    }
                }
            }
        }

        bool TryGetDailyPOC(DateTime day, out double price, out bool tested, out int index)
        {
            for (int i = PocCount - 1; i >= 0; i--)
            {
                if (POCDay[i].Date == day.Date)
                {
                    price = POCPrice[i]; tested = POCTested[i]; index = i;
                    return true;
                }
            }
            price = double.NaN; tested = false; index = -1;
            return false;
        }

        bool TryGetNearestUntestedPOCAbove(double refPrice, out double price, out int index)
        {
            price = double.NaN; index = -1;
            double best = double.PositiveInfinity;
            for (int i = PocCount - 1; i >= 0; i--)
            {
                if (POCTested[i]) continue;
                double p = POCPrice[i];
                if (p > refPrice && (p - refPrice) < best)
                {
                    best = p - refPrice; price = p; index = i;
                }
            }
            return index >= 0;
        }

        bool TryGetNearestUntestedPOCBelow(double refPrice, out double price, out int index)
        {
            price = double.NaN; index = -1;
            double best = double.PositiveInfinity;
            for (int i = PocCount - 1; i >= 0; i--)
            {
                if (POCTested[i]) continue;
                double p = POCPrice[i];
                if (p < refPrice && (refPrice - p) < best)
                {
                    best = refPrice - p; price = p; index = i;
                }
            }
            return index >= 0;
        }

        bool TryPickShortPOCTargetRR(double entryPrice, double sl, double minRR, out double tp, out int pocIdx)
        {
            tp = double.NaN; pocIdx = -1;
            var candIdx = Enumerable.Range(0, PocCount)
                .Where(i => !POCTested[i] && POCPrice[i] < entryPrice)
                .OrderBy(i => (entryPrice - POCPrice[i])).ToList();
            if (candIdx.Count == 0) return false;
            double risk = sl - entryPrice;
            if (risk <= 0) return false;
            foreach (var i in candIdx)
            {
                double candidateTP = POCPrice[i];
                double reward = entryPrice - candidateTP;
                double rr = reward / risk;
                if (reward > 0 && rr >= minRR) { tp = candidateTP; pocIdx = i; return true; }
            }
            return false;
        }

        bool TryPickLongPOCTargetRR(double entryPrice, double sl, double minRR, out double tp, out int pocIdx)
        {
            tp = double.NaN; pocIdx = -1;
            var candIdx = Enumerable.Range(0, PocCount)
                .Where(i => !POCTested[i] && POCPrice[i] > entryPrice)
                .OrderBy(i => (POCPrice[i] - entryPrice)).ToList();
            if (candIdx.Count == 0) return false;
            double risk = entryPrice - sl;
            if (risk <= 0) return false;
            foreach (var i in candIdx)
            {
                double candidateTP = POCPrice[i];
                double reward = candidateTP - entryPrice;
                double rr = reward / risk;
                if (reward > 0 && rr >= minRR) { tp = candidateTP; pocIdx = i; return true; }
            }
            return false;
        }

        #endregion
    }
}