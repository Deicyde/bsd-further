/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

import Lean
public import OAI.NumberTheory.BSD.RADCOM.LowerShort
public import OAI.NumberTheory.RankCircuits.Arithmetic
import OAI.NumberTheory.BSD.RADCOM.C02.ApproximationProof
import OAI.NumberTheory.BSD.RADCOM.C02.ArchMotion.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Casting
import OAI.NumberTheory.BSD.RADCOM.C02.Book.Encode
import OAI.NumberTheory.BSD.RADCOM.C02.Book.EnterStage
import OAI.NumberTheory.BSD.RADCOM.C02.Book.LimitBook
import OAI.NumberTheory.BSD.RADCOM.C02.Book.TransportBook
import OAI.NumberTheory.BSD.RADCOM.C02.Charge.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Arithmetic
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Double
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Drift
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Economics
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Produce
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Secant
import OAI.NumberTheory.BSD.RADCOM.C02.Compare.Sound
import OAI.NumberTheory.BSD.RADCOM.C02.Deliver.Tour
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.CopyGroup
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.March
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.Price
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.Trees
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Down.Value
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.ExtendAPI
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.ExtendPay
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Inner.CellProvider
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Inner.Horizon
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Inner.Residue
import OAI.NumberTheory.BSD.RADCOM.C02.Dusk.Wing
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Attach
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Drop.Grow
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Garden
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Harvest
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Plot.Bound
import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Raise.Optimal
import OAI.NumberTheory.BSD.RADCOM.C02.Flight.Cold
import OAI.NumberTheory.BSD.RADCOM.C02.Flight.LandingProof
import OAI.NumberTheory.BSD.RADCOM.C02.Gaussian.Focus
import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Decode
import OAI.NumberTheory.BSD.RADCOM.C02.Glyph.Ink
import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Song.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Graph.Stable
import OAI.NumberTheory.BSD.RADCOM.C02.Keep
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Buckets.Service
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Launch
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Sources
import OAI.NumberTheory.BSD.RADCOM.C02.Market.Vat.Cellar
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.MomentProof
import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Realize
import OAI.NumberTheory.BSD.RADCOM.C02.PP.Finish
import OAI.NumberTheory.BSD.RADCOM.C02.Panorama
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Apartment
import OAI.NumberTheory.BSD.RADCOM.C02.Print.Foundry
import OAI.NumberTheory.BSD.RADCOM.C02.Print.PaintDistance
import OAI.NumberTheory.BSD.RADCOM.C02.Produce
import OAI.NumberTheory.BSD.RADCOM.C02.ProveEnhanced
import OAI.NumberTheory.BSD.RADCOM.C02.Radio.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Radio.Stage
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.DensityProof
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.MaterialProof
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.Play
import OAI.NumberTheory.BSD.RADCOM.C02.Rays.RecordsProof
import OAI.NumberTheory.BSD.RADCOM.C02.Segment.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Sep.PanelProof
import OAI.NumberTheory.BSD.RADCOM.C02.Sep.VictoryProof
import OAI.NumberTheory.BSD.RADCOM.C02.SepNeutral
import OAI.NumberTheory.BSD.RADCOM.C02.SepUP
import OAI.NumberTheory.BSD.RADCOM.C02.Slide.Service
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Calibrate
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.DigitMove.Service
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Fan.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Shear.Book
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Slice.Stage
import OAI.NumberTheory.BSD.RADCOM.C02.Stamp.Transfer
import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Assembly
import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Proof
import OAI.NumberTheory.BSD.RADCOM.C02.TPM.Service
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Exact.Representation
import OAI.NumberTheory.BSD.RADCOM.C02.Window.Preserve
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.BoxProvider
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.DigitProvider
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.JetProviders
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.RowProviders
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Make.Service
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Simulate.Service
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Conditioning
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Existence
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.Peeling
import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Win.UltraTrial
import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Assembly
import OAI.NumberTheory.BSD.RADCOM.C03.Casting.Reduction
import OAI.NumberTheory.BSD.RADCOM.C03.Casting.SpecProof
import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.ChartTheory
import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Exists
import OAI.NumberTheory.BSD.RADCOM.C03.Envelope.Move
import OAI.NumberTheory.BSD.RADCOM.C03.Iteration.Service
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.ArrowProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Assembly
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.CutProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.DiagProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.FormComplete
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.FractionProof
import OAI.NumberTheory.BSD.RADCOM.C03.Limit.PlaceProof
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.CalibrateProof
import OAI.NumberTheory.BSD.RADCOM.C03.Lit.CoordTheoryProof
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.FlagRules
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.FreshProof
import OAI.NumberTheory.BSD.RADCOM.C03.StageRef.Grid
import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Proof
import OAI.NumberTheory.BSD.RADCOM.C03.Strong.Pin
import OAI.NumberTheory.BSD.RADCOM.C04.Completion.Service
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Accounts
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.ArcProof
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Bridge
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Forcing
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.PanelProof
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Subdivide
import OAI.NumberTheory.BSD.RADCOM.C04.Diagonal.Thin
import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Specialization
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.Proof.Service
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UI.Service
import OAI.NumberTheory.BSD.RADCOM.C04.Exact.UL.Service
import OAI.NumberTheory.BSD.RADCOM.C04.FA.AssemblyProof
import OAI.NumberTheory.BSD.RADCOM.C04.FA.ProvideHarvest
import OAI.NumberTheory.BSD.RADCOM.C04.FA.ProvidePacer
import OAI.NumberTheory.BSD.RADCOM.C04.FA.ProvideRipen
import OAI.NumberTheory.BSD.RADCOM.C04.FA.Relay.Provide
import OAI.NumberTheory.BSD.RADCOM.C04.First.CanvasProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.DigitProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.DrawingProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.EngineProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.FieldProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.KoszulProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.LowerProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.ProjectionProof
import OAI.NumberTheory.BSD.RADCOM.C04.First.SlotProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.AxisImageProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.CoreProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HWallsProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetFinish
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.JetPeak
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.KitProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerProof
import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.ShortenProof
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.CostsProof
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.GeometryProof
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.LaunchProof
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.LocalProof
import OAI.NumberTheory.BSD.RADCOM.C04.Join.CompanyProof
import OAI.NumberTheory.BSD.RADCOM.C04.Join.ConstructionProof
import OAI.NumberTheory.BSD.RADCOM.C04.Join.PairProof
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.CastRx
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.LimitCoords
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.ReceiveProof
import OAI.NumberTheory.BSD.RADCOM.C04.Lift.TransferProof
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.PricingProof
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.ShorteningProof
import OAI.NumberTheory.BSD.RADCOM.C04.Packet.TransportProof
import OAI.NumberTheory.BSD.RADCOM.C04.Raster.Provider
import OAI.NumberTheory.BSD.RADCOM.C04.Recovery.Provide
import OAI.NumberTheory.BSD.RADCOM.C04.Search.Proof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.AdvanceProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.BinProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.CatalogProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.FoundProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.LaunchProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.NavigateProof
import OAI.NumberTheory.BSD.RADCOM.C04.Seek.OrdersProof
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Provider
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Split
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.DetProof
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.FreezeProof
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.RayProof
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.TheoryProof
import OAI.NumberTheory.BSD.RADCOM.C04.Workshop
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Asymptotic
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Binary
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Collapse
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Condition
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.LA.Shear
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.LA.Spectral
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.LedgerProof
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Optimize
import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Rotation
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Assembly
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Collapse
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.InputProof
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.Iterate
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.PrepareProof
import OAI.NumberTheory.BSD.RADCOM.C05.Coupling.TransportProof
import OAI.NumberTheory.BSD.RADCOM.C05.Cult.Service
import OAI.NumberTheory.BSD.RADCOM.C05.EI.AdvancedProof
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.MatrixLimitProvider
import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Extraction
import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Gap
import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Sharp
import OAI.NumberTheory.BSD.RADCOM.C05.FrameBridge.Zoom
import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Theorem
import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Assembly
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Construction
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Detection
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Extraction
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Score.Proof
import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Conclusion
import OAI.NumberTheory.BSD.RADCOM.C05.GridLaw.Limit
import OAI.NumberTheory.BSD.RADCOM.C05.Law.Assemble
import OAI.NumberTheory.BSD.RADCOM.C05.Law.ToolsProof
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.ClearanceProof
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Complete
import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Send
import OAI.NumberTheory.BSD.RADCOM.C05.Post.AppendingProof
import OAI.NumberTheory.BSD.RADCOM.C05.Post.VariationProof
import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Develop
import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Dial
import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Exposure
import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Production
import OAI.NumberTheory.BSD.RADCOM.C05.Sat.Proof
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Assembly
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Input
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Retain
import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Trident
import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.First
import OAI.NumberTheory.BSD.RADCOM.C06.Diagonal.Second
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Fresh
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Initial
import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Joint
import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.AlignProof
import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.ClosureProof
import OAI.NumberTheory.BSD.RADCOM.C06.Orientation.Syn.Synthesis
import OAI.NumberTheory.BSD.RADCOM.C06.PP.Coherence
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Clear.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.LastProof
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.PlayProof
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Stage.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.QGram.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Close
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Compact
import OAI.NumberTheory.BSD.RADCOM.C06.Split.GameFinish
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Keep
import OAI.NumberTheory.BSD.RADCOM.C06.Split.Return.Assembly
import OAI.NumberTheory.BSD.RADCOM.C06.Split.SightFinish
import OAI.NumberTheory.BSD.RADCOM.C06.Split.ViewFinish
import OAI.NumberTheory.BSD.RADCOM.C06.StageProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.CashCompact
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.CastingProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Director
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Exit
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.FoundationProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grade.Proof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Machine.Via
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Optimize
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.PromotionProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.PropagationProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.SeedProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.SightProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.SupplyProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.UnfreezeProof
import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.UsePress
import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Assemble
import OAI.NumberTheory.BSD.RADCOM.C07.A.Loom.Finish
import OAI.NumberTheory.BSD.RADCOM.C07.A.Proof.Main
import OAI.NumberTheory.BSD.RADCOM.C07.A.Reed.Provide
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Cone.Finish
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cost.Mean.Theorem
import OAI.NumberTheory.BSD.RADCOM.C07.B.Joint.Theory
import OAI.NumberTheory.BSD.RADCOM.C07.B.Masks.MaskTheory
import OAI.NumberTheory.BSD.RADCOM.C07.B.Masks.Scale
import OAI.NumberTheory.BSD.RADCOM.C07.B.Move.Calibrate
import OAI.NumberTheory.BSD.RADCOM.C07.B.PEC.Theory
import OAI.NumberTheory.BSD.RADCOM.C07.B.PEC.Vertical
import OAI.NumberTheory.BSD.RADCOM.C07.B.Retrofit.Engine
import OAI.NumberTheory.BSD.RADCOM.C07.B.Switch.Proof
import OAI.NumberTheory.BSD.RADCOM.C07.B.Two.Reduction
import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.SeedProof
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Assembly
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Carry
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Display
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.FrameProof
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Motion
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Price
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Rates
import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Signal
import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.Assembly
import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.Motor
import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.Price
import OAI.NumberTheory.BSD.RADCOM.C07.C.Build.Vertical
import OAI.NumberTheory.BSD.RADCOM.C07.C.Cross.Proof
import OAI.NumberTheory.BSD.RADCOM.C07.C.Loop.BridgeProof
import OAI.NumberTheory.BSD.RADCOM.C07.C.RF.Build
import OAI.NumberTheory.BSD.RADCOM.C07.C.Rebase.Main
import OAI.NumberTheory.BSD.RADCOM.C07.C.Support.Service
import OAI.NumberTheory.BSD.RADCOM.C07.C.Triple.Wall
import OAI.NumberTheory.BSD.RADCOM.C07.C.Unary.Proof
import OAI.NumberTheory.BSD.RADCOM.C07.D.Cal
import OAI.NumberTheory.BSD.RADCOM.C07.D.LocalProof
import OAI.NumberTheory.BSD.RADCOM.C07.D.Loop
import OAI.NumberTheory.BSD.RADCOM.C07.D.Move
import OAI.NumberTheory.BSD.RADCOM.C07.D.RawProof
import OAI.NumberTheory.BSD.RADCOM.C07.D.Read
import OAI.NumberTheory.BSD.RADCOM.C07.D.Realize
import OAI.NumberTheory.BSD.RADCOM.C07.D.Schedule
import OAI.NumberTheory.BSD.RADCOM.C07.D.StageProof
import OAI.NumberTheory.BSD.RADCOM.C07.E.Cal.Calibration
import OAI.NumberTheory.BSD.RADCOM.C07.E.CollisionLoss
import OAI.NumberTheory.BSD.RADCOM.C07.E.InputProof
import OAI.NumberTheory.BSD.RADCOM.C07.E.KDProof
import OAI.NumberTheory.BSD.RADCOM.C07.E.KernelProof
import OAI.NumberTheory.BSD.RADCOM.C07.E.PushProof
import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Separation
import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Proof
import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Comm
import OAI.NumberTheory.BSD.RADCOM.C08.Approx.Polarize
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionRules
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Atlas
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Audit
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Focus
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Fuse
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Gain
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Kernels
import OAI.NumberTheory.BSD.RADCOM.C08.Core.PadsProof
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Passage
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Algebra
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Phase
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Price
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Rectangle
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Section
import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.Star
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Assembly
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.LiftProof
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Mixed
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Seat
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Padding
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Prepare
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.RightProof
import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Slide.Service
import OAI.NumberTheory.BSD.RADCOM.C08.Hat.Proof
import OAI.NumberTheory.BSD.RADCOM.C08.Persist.Proof
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.GearProof
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Match
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.RawProof
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.StableProof
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Fun
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Optimizer
import OAI.NumberTheory.BSD.RADCOM.C08.Split.Combine
import OAI.NumberTheory.BSD.RADCOM.C08.Split.SpineBuild
import OAI.NumberTheory.BSD.RADCOM.C08.Split.VenueBuild
import OAI.NumberTheory.BSD.RADCOM.C09.Base.Shade
import OAI.NumberTheory.BSD.RADCOM.C09.Center.Finish
import OAI.NumberTheory.BSD.RADCOM.C09.Chart.FreeBox
import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Numeric
import OAI.NumberTheory.BSD.RADCOM.C09.Masks.Supply
import OAI.NumberTheory.BSD.RADCOM.C09.Matrix.Proof
import OAI.NumberTheory.BSD.RADCOM.C09.Stage
import OAI.NumberTheory.BSD.RADCOM.C09.Star.PanProof
import OAI.NumberTheory.BSD.RADCOM.C09.Star.SHService
import OAI.NumberTheory.BSD.RADCOM.C09.Star.WeaverService
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.LawProof
import OAI.NumberTheory.BSD.RADCOM.C09.Volume.MiddleProof
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.RoomService
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Bank.Portfolio
import OAI.NumberTheory.BSD.RADCOM.C10.Calib.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Close.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Collage.Total
import OAI.NumberTheory.BSD.RADCOM.C10.First.Lift
import OAI.NumberTheory.BSD.RADCOM.C10.First.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Foliage.Service
import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Tower
import OAI.NumberTheory.BSD.RADCOM.C10.Inking.Harness
import OAI.NumberTheory.BSD.RADCOM.C10.Inking.Limit
import OAI.NumberTheory.BSD.RADCOM.C10.Inking.Platen
import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Provider
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Assemble
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Moment
import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Recovery
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Freeze
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Recovery
import OAI.NumberTheory.BSD.RADCOM.C10.Rec.Return
import OAI.NumberTheory.BSD.RADCOM.C10.Site.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.FinalLens
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Finish
import OAI.NumberTheory.BSD.RADCOM.C10.Slots.Projection
import OAI.NumberTheory.BSD.RADCOM.C10.Spectator.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Sweep.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Var.Endpoint
import OAI.NumberTheory.BSD.RADCOM.C10.Var.Proof
import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Decouple
import OAI.NumberTheory.BSD.RADCOM.C10.Wiring
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Horizontal
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Root
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Sequence
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Vert.Seal
import OAI.NumberTheory.BSD.RADCOM.C11.Build.Vert.Step
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Frame.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Launch.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Market.Sell
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Pencil.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Planes.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Products.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Calls
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Grade
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Limit
import OAI.NumberTheory.BSD.RADCOM.C11.Compare.Sheet
import OAI.NumberTheory.BSD.RADCOM.C11.Cost.Proof
import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Assign.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Couple.Provider
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Hull
import OAI.NumberTheory.BSD.RADCOM.C11.Fam.Lift.Service
import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Bridge
import OAI.NumberTheory.BSD.RADCOM.C11.Ferry.Land
import OAI.NumberTheory.BSD.RADCOM.C11.Frames.Cyl
import OAI.NumberTheory.BSD.RADCOM.C11.Frames.Proof
import OAI.NumberTheory.BSD.RADCOM.C11.GVal.APIPf
import OAI.NumberTheory.BSD.RADCOM.C11.GradeStep.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Gram.Thin
import OAI.NumberTheory.BSD.RADCOM.C11.Guarding.Proof
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.Axis.Service
import OAI.NumberTheory.BSD.RADCOM.C11.Interp.SecProvider
import OAI.NumberTheory.BSD.RADCOM.C11.Joint.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Match.Selection
import OAI.NumberTheory.BSD.RADCOM.C11.Match.TraceStep
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Analysis.Diagonal
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Chamber.Moment
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Corridor.Closure
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.Evaluator.Provider
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.MomentPf
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.PassagePf
import OAI.NumberTheory.BSD.RADCOM.C11.Moment.ProbePf
import OAI.NumberTheory.BSD.RADCOM.C11.Pad.Limit
import OAI.NumberTheory.BSD.RADCOM.C11.Pad.Split
import OAI.NumberTheory.BSD.RADCOM.C11.Palette.Provide
import OAI.NumberTheory.BSD.RADCOM.C11.Power.CatProvider
import OAI.NumberTheory.BSD.RADCOM.C11.Power.GradeProvider
import OAI.NumberTheory.BSD.RADCOM.C11.Power.RealProvider
import OAI.NumberTheory.BSD.RADCOM.C11.Projection.Provider
import OAI.NumberTheory.BSD.RADCOM.C11.Score.ChartProof
import OAI.NumberTheory.BSD.RADCOM.C11.Score.ColumnShiftProof
import OAI.NumberTheory.BSD.RADCOM.C11.Score.EnergyProof
import OAI.NumberTheory.BSD.RADCOM.C11.Score.SandwichProof
import OAI.NumberTheory.BSD.RADCOM.C11.Score.ScoreProof
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.ClampProof
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.BasicProof
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.IntervalProof
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Degree.PencilProof
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Post.Lift
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Post.Rectangle
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.PrefixProof
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Product.Theorem
import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Surface.Theorem
import OAI.NumberTheory.BSD.RADCOM.C11.SpectralSplit.Resolve
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Deterministic
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Neutral.Plane
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Neutral.Transparency
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.PureProof
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Shear.Main
import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.SingleProof
import OAI.NumberTheory.BSD.RADCOM.C11.Spine
import OAI.NumberTheory.BSD.RADCOM.C11.Tree.HiddenProof
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Amplification
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Audit
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Balance
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Calibration
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Knot
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Variational
import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.InstallProof
import OAI.NumberTheory.BSD.RADCOM.C11.WordGrid.RichProof
import OAI.NumberTheory.BSD.RADCOM.C11.XY.ReadProof
import OAI.NumberTheory.BSD.RADCOM.C12.Axes.Synthesis
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Accounts
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.BakeProof
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.ConditionProof
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Eval.Complete
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.PadProof
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Recover
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.RefineProof
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Rigid
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Run
import OAI.NumberTheory.BSD.RADCOM.C12.Calibration.Specialization
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BakeProof.Service
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.BareProof.Polar
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.FlatProof.Service
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.OuterProof
import OAI.NumberTheory.BSD.RADCOM.C12.Diag.PackProof.Service
import OAI.NumberTheory.BSD.RADCOM.C12.Diagonal.Proof
import OAI.NumberTheory.BSD.RADCOM.C12.Install
import OAI.NumberTheory.BSD.RADCOM.C12.StageProof
import OAI.NumberTheory.BSD.RADCOM.C13.Amp.Service
import OAI.NumberTheory.BSD.RADCOM.C13.Assembly
import OAI.NumberTheory.BSD.RADCOM.C13.AxisSetup
import OAI.NumberTheory.BSD.RADCOM.C13.Bank.Proof
import OAI.NumberTheory.BSD.RADCOM.C13.BuildMix.SeedProof
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Comparison
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Form
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Dawn.Main
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.PixelValues
import OAI.NumberTheory.BSD.RADCOM.C13.Calibration.Transfer
import OAI.NumberTheory.BSD.RADCOM.C13.Center.Service
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Energy
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Joint
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Pairing.Main
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Quadratic
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Rule
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Single
import OAI.NumberTheory.BSD.RADCOM.C13.Conservation.Tensor
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Deck.Relay
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Main
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Sow
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Sprout
import OAI.NumberTheory.BSD.RADCOM.C13.Cube.Grade.Tiles
import OAI.NumberTheory.BSD.RADCOM.C13.Match.Comparison
import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Boxing
import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Geometry
import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Numeric
import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Receiving
import OAI.NumberTheory.BSD.RADCOM.C13.Trial.Shipping
import OAI.NumberTheory.BSD.RADCOM.C13.Vertical.Conclusion
import OAI.NumberTheory.BSD.RADCOM.C14.Back.LocalKit
import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Flame.Output
import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Flame.Stabilize
import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Lit.Proof
import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Seeds.Proof
import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Beam.Proof
import OAI.NumberTheory.BSD.RADCOM.C14.Compare.HorizontalProof
import OAI.NumberTheory.BSD.RADCOM.C14.Compare.Proof
import OAI.NumberTheory.BSD.RADCOM.C14.Crash.Impact
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Echo
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Final
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.InterferenceProof
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.ReadoutProof
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.ResonanceProof
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.PrimitiveProof
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.ReceptionProof
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.SurvivalProof
import OAI.NumberTheory.BSD.RADCOM.C14.Drum.Wave
import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Dictionary
import OAI.NumberTheory.BSD.RADCOM.C14.Duo.Paired
import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.OneTag
import OAI.NumberTheory.BSD.RADCOM.C14.Folding.Service
import OAI.NumberTheory.BSD.RADCOM.C14.Gadget.Redeem
import OAI.NumberTheory.BSD.RADCOM.C14.Lifting
import OAI.NumberTheory.BSD.RADCOM.C14.Packets.Proof
import OAI.NumberTheory.BSD.RADCOM.C14.Reel.Rigidity
import OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Final
import OAI.NumberTheory.BSD.RADCOM.C14.Ridge.Thicken
import OAI.NumberTheory.BSD.RADCOM.C14.Shelf.Collision
import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Assembly
import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Shelf.Provider
import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Placement
import OAI.NumberTheory.BSD.RADCOM.C14.Terrain.Ridge
import OAI.NumberTheory.BSD.RADCOM.C15.AlignProof
import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Axis
import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Combine
import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Descent
import OAI.NumberTheory.BSD.RADCOM.C15.Endpoint.Splitting
import OAI.NumberTheory.BSD.RADCOM.C15.Force
import OAI.NumberTheory.BSD.RADCOM.C15.Propagation.Found
import OAI.NumberTheory.BSD.RADCOM.C15.StageProof
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.Proof
import OAI.NumberTheory.BSD.RADCOM.Cat.Abel.UpToService
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.Kit
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.Mirror
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WhiskeringService
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.FreeProvider
import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Existence
import OAI.NumberTheory.BSD.RADCOM.EC.C11.AmpleProvider
import OAI.NumberTheory.BSD.RADCOM.EC.C11.CodeProvider
import OAI.NumberTheory.BSD.RADCOM.EC.C11.Diagram
import OAI.NumberTheory.BSD.RADCOM.EC.C11.Gauge
import OAI.NumberTheory.BSD.RADCOM.EC.C11.PathProvider
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.FrameProof
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RankProof
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.RowsProof
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.SplitProof
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.StackProof
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Cube
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.PositiveProof
import OAI.NumberTheory.BSD.RADCOM.EC.H.Proof
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Detect
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.DivLES
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.DivisionProof
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Endpoint
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Horizontal
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Literal
import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Model
import OAI.NumberTheory.BSD.RADCOM.EC.Local.BandStack
import OAI.NumberTheory.BSD.RADCOM.EC.Local.RowProof
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.BandBasis
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.BandProof
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.PeakProof
import OAI.NumberTheory.BSD.RADCOM.EC.RR.Inputs
import OAI.NumberTheory.BSD.RADCOM.EC.RR.Provider
import OAI.NumberTheory.BSD.RADCOM.EC.Sand.Provision
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Build.Finish
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Bridge
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.ProofRR
import OAI.NumberTheory.BSD.RADCOM.EC.Unary.ProofShifts
import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.BaseChange
import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Conclusion
import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Inputs
import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Generic
import OAI.NumberTheory.BSD.RADCOM.Hub.Compare.Lift
import OAI.NumberTheory.BSD.RADCOM.Hub.Heavy
import OAI.NumberTheory.BSD.RADCOM.Hub.Hull.Realize
import OAI.NumberTheory.BSD.RADCOM.Hub.Hull.Trim
import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Compact
import OAI.NumberTheory.BSD.RADCOM.Hub.Ink.Saturation
import OAI.NumberTheory.BSD.RADCOM.Hub.Positive.Return
import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.ConstSpect
import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.NProof
import OAI.NumberTheory.BSD.RADCOM.Hub.Spine
import OAI.NumberTheory.BSD.RADCOM.IsoSat.Conclusion
import OAI.NumberTheory.BSD.RADCOM.LitMult.Proof
import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Assembly
import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Plotting
import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Terms
import OAI.NumberTheory.BSD.RADCOM.MRP.Projection
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Estimate
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.Laws
import OAI.NumberTheory.BSD.RADCOM.MRP.Record.SelectionProof
import OAI.NumberTheory.BSD.RADCOM.Mix.Construction
import OAI.NumberTheory.BSD.RADCOM.Mix.DisplaceProof
import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySlope
import OAI.NumberTheory.BSD.RADCOM.Mix.MarkerProof
import OAI.NumberTheory.BSD.RADCOM.Mix.PacketProof
import OAI.NumberTheory.BSD.RADCOM.Mix.Restoration
import OAI.NumberTheory.BSD.RADCOM.Mix.ShearProof
import OAI.NumberTheory.BSD.RADCOM.Mix.TransferProof
import OAI.NumberTheory.BSD.RADCOM.Pencil.Family.Proof
import OAI.NumberTheory.BSD.RADCOM.Pencil.Proof.Laws
import OAI.NumberTheory.BSD.RADCOM.Pencil.Steps
import OAI.NumberTheory.BSD.RADCOM.Pencil.WordFamily
import OAI.NumberTheory.BSD.RADCOM.Pressure.Tensor
import OAI.NumberTheory.BSD.RADCOM.ST.CheapProof
import OAI.NumberTheory.BSD.RADCOM.ST.ChebotProof
import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Provide
import OAI.NumberTheory.BSD.RADCOM.ST.Finish
import OAI.NumberTheory.BSD.RADCOM.ST.Upgrade
import OAI.NumberTheory.HeckeWeil.AR.ProductProof
import OAI.NumberTheory.HeckeWeil.AR.Recognition
import OAI.NumberTheory.HeckeWeil.AR.RescaleCost
import OAI.NumberTheory.HeckeWeil.AR.Revaluation
import OAI.NumberTheory.HeckeWeil.AR.ScoreProof
import OAI.NumberTheory.HeckeWeil.AR.Transverse
import OAI.NumberTheory.HeckeWeil.EN.ProveIntegral
import OAI.NumberTheory.HeckeWeil.G.ResetProof
import OAI.NumberTheory.HeckeWeil.T.Proof
import OAI.NumberTheory.RankCircuits.Place.Complete
import OAI.NumberTheory.ShaFiniteness.Thermal.Packing

/-!
# Vanishing gives points on short models

Each block lists the lemmas that supply the requested interfaces. Recurring
intermediate results have names so later stages can share their proofs.
-/

namespace OAI.NumberTheory.BSD.RADCOM

open Lean Meta Elab Term in
/-- Match each requested proposition to the theorem providing it. Every argument is
another proposition in the same finite list. The kernel checks the resulting application. -/
private meta partial def provide (ps : NameMap Name) (goal : Expr) : MetaM Expr := do
  let goal ← instantiateMVars goal
  let some key := goal.getAppFn.constName? | throwError "Expected a named goal, got {goal}"
  let some name := ps.find? key
    | throwError "Missing provider for {goal}"
  let f ← mkConstWithFreshMVarLevels name
  let (args, _, result) ← forallMetaTelescope (← inferType f)
  unless ← isDefEq result goal do throwError "{name} cannot provide {goal}"
  for a in args do
    unless ← a.mvarId!.isAssigned do
      a.mvarId!.assign (← provide (ps.erase key) (← inferType a))
  instantiateMVars (mkAppN f args)

local syntax (name := fromProviders) "from_providers " ident+ : term

open Lean Meta Elab Term in
@[local term_elab fromProviders] private meta def assemble : TermElab := fun stx goal? => do
  let some goal := goal? | throwPostpone
  let ids := stx[1].getArgs
  let mut ps : NameMap Name := {}
  for id in ids do
    let n ← realizeGlobalConstNoOverloadWithInfo id
    let key ← forallTelescope (← getConstInfo n).type fun _ t => do
      let some k := t.getAppFn.constName? | throwErrorAt id "Expected a named proposition"
      pure k
    if ps.contains key then throwErrorAt id "Two providers for {key}"
    ps := ps.insert key n
  provide ps goal

theorem Join.Unary : Unary :=
  from_providers unary Curve.thetaPositive cubeLaw unaryRR

theorem Join.UnaryCover : UnaryCover :=
  from_providers unaryCover unaryDivide jetDivision cubeLaw Join.Unary unaryFactor

theorem Join.Curve.RR : Curve.RR :=
  from_providers RRAux.provide RRAux.cohomology AG.cohigher RRAux.elliptic Curve.thetaPositive
    Join.UnaryCover unaryCoh unaryShifts cubeLaw unaryStable unaryStableInput jetDivision
    Join.Unary RRAux.widths RRAux.diagonalization unaryRR

theorem Join.Curve.WidthRank : Curve.WidthRank :=
  from_providers Curve.widthRank cubeLaw Join.Curve.RR AG.cohigher

theorem Join.HW.AR.RecognitionAPI.{u} : HeckeWeil.AR.RecognitionAPI.{u} :=
  from_providers HeckeWeil.AR.recognitionAPI

theorem Join.JetRowThm : JetRowThm :=
  from_providers Curve.RowAux.jetRow_service cubeLaw Curve.Lattes.api bandStack Join.Unary
    jetDivision Curve.BandChange.basis

theorem Join.HW.Ent.IntegralAPI : HeckeWeil.Ent.IntegralAPI :=
  from_providers HeckeWeil.Ent.ENProof.integralAPI

theorem Join.HW.AR.TransverseAPI.{u} : HeckeWeil.AR.TransverseAPI.{u} :=
  from_providers HeckeWeil.AR.transverseAPI

theorem Join.HW.T.GetsAPI : HeckeWeil.T.GetsAPI :=
  from_providers HeckeWeil.T.API.toGetsAPI HeckeWeil.T.api

theorem Join.HW.T.WidthAPI : HeckeWeil.T.WidthAPI :=
  from_providers HeckeWeil.T.API.toWidthAPI HeckeWeil.T.api

theorem Join.HW.T.ScoreAPI : HeckeWeil.T.ScoreAPI :=
  from_providers HeckeWeil.T.API.toScoreAPI HeckeWeil.T.api

theorem Join.Dusk.CellAPI : Dusk.CellAPI :=
  from_providers Dusk.Inner.cells Witt.rowAPI Witt.transferAPI

theorem Join.Dusk.BranchAPI : Dusk.BranchAPI :=
  from_providers Dusk.Down.branchService Witt.jetRowAPI Rostrum.prism Dusk.pay_api
    Join.Dusk.CellAPI Witt.rowAPI Dusk.digit_api

theorem Join.Rostrum.MarketTheorem : Rostrum.MarketTheorem :=
  from_providers Rostrum.marketTheorem Rostrum.backend Rostrum.Winery.provide
    TPM.Bucketing.serviceBuckets TPM.Motion.arch_motion Rostrum.wapi Rostrum.prism
    Dusk.Inner.legacy Join.Dusk.CellAPI Dusk.digit_api Join.Dusk.BranchAPI Witt.jetForceAPI
    Witt.jetRowAPI Rostrum.Bureau.panorama Dusk.Down.boxCopyService Dusk.Inner.residues
    Dusk.pay_api Witt.rowAPI Fan.density_service Rostrum.supplied

theorem Join.CT.SlideAPI : CT.SlideAPI :=
  from_providers CT.slide_provider Fan.density_service Dusk.digit_api Join.Dusk.CellAPI
    Join.Dusk.BranchAPI Dusk.Down.boxCopyService Dusk.Inner.residues Dusk.pay_api Witt.rowAPI
    Witt.jetRowAPI Rostrum.prism Dusk.Down.boxPriceService

theorem Join.CT.TradeAPI : CT.TradeAPI :=
  from_providers CT.tradeProof CT.wardAPI CT.weatherAPI CT.doubleAPI CT.economics CT.secantAPI
    CT.produce Join.Dusk.BranchAPI Dusk.digit_api Join.Dusk.CellAPI Join.CT.SlideAPI

theorem Join.CT.ArithmeticAPI : CT.ArithmeticAPI :=
  @CT.arithmeticAPI
    TPM.supply
    (@TPM.LandingProof.provide Join.HW.T.ScoreAPI) Stamp.coldTransfer Join.Rostrum.MarketTheorem
    (@CT.Deliver.delivery Join.HW.T.ScoreAPI Join.CT.TradeAPI Charge.charge
       (@Stamp.ticketRegularity Join.HW.T.ScoreAPI Join.HW.T.WidthAPI Join.HW.T.GetsAPI))
    Join.CT.TradeAPI Join.Dusk.BranchAPI Join.CT.SlideAPI

theorem Join.Rays.Material : Rays.Material :=
  from_providers Rays.material_service Fan.density_service Dusk.realize_provider
    Join.Dusk.CellAPI Dusk.digit_api Join.Dusk.BranchAPI Witt.rowAPI Witt.boxAPI Witt.digitAPI
    Rostrum.prism Witt.jetRowAPI Dusk.Down.boxPriceService Dusk.Down.boxCopyService
    Dusk.Inner.residues Dusk.pay_api Dusk.provideAskCopy Dusk.Down.askCostService

theorem Join.C02.Opening : C02.Opening :=
  from_providers CT.opening Sep.victoryAPI Sep.panelAPI Join.HW.T.GetsAPI Join.HW.T.WidthAPI
    Join.HW.T.ScoreAPI HeckeWeil.T.API.toVolAPI HeckeWeil.T.api HeckeWeil.T.API.toStripAPI
    Sep.Hall.segment_api Join.CT.ArithmeticAPI Print.printers Print.Table.factory
    Moment.Glue.api Moment.momentGoal HeckeWeil.AR.displAPI HeckeWeil.AR.revalAPI
    HeckeWeil.AR.productDisplAPI PP.Target.realizes Print.saneGoal Stamp.transfer
    Stamp.Shear.estimate Stamp.Digit.digitMove Stamp.Fan.bounds Stamp.sliceAPI Stamp.readout
    HeckeWeil.AR.strikeAPI Print.paintLawsAPI Print.paintDistAPI CT.radio Rays.play
    Rays.deliverRecords Join.Rays.Material Witt.digitAPI Graph.Song.sampleGoal Print.apartment
    Enlarge.provideStart Enlarge.provideEnlargeAPI Enlarge.provideRaising
    Enlarge.providePlanting Enlarge.provideCombining Enlarge.provideAssignment
    Enlarge.provideTransfer

theorem Join.C04.PairSupply : @C04.Join.PairSupply Join.HW.AR.RecognitionAPI.{1} :=
  from_providers C04.Join.pairSupply Join.HW.AR.RecognitionAPI HeckeWeil.AR.strikeAPI
    HeckeWeil.AR.instAngleAPI Find.foundAPI Find.navigate logChebot Find.advance Find.Play.bins
    Find.Play.orders Find.Search.required Find.generatorCatalog Find.launch
    C04.Lift.provide_transfer Jet.launchAPI Jet.geometryAPI HeckeWeil.AR.cutAPI Join.JetRowThm
    Curve.rowStack bandStack cubeLaw Join.Unary jetDivision Curve.BandChange.basis
    Curve.Lattes.api Curve.packetFields rowContact RankCircuits.placeAPI C04.Join.company
    Join.HW.Ent.IntegralAPI HeckeWeil.AR.scoreAPI HeckeWeil.AR.displAPI Tape.approximation
    Witt.digitAPI Witt.boxAPI Rostrum.prism C02.produce HeckeWeil.AR.rescaleAPI
    HeckeWeil.G.resetAPI Join.HW.AR.TransverseAPI Graph.service_proof C02.provideWindows
    C02.Gaussian.Focus.api C02.festival Join.C02.Opening C02.Sync.sync C02.Sync.core
    First.Workshop.factory HeckeWeil.Ent.Both.provide First.seed_thm First.slotStage
    C04.Engine.engineThm First.drawingStage First.canvasStage First.lowerStage First.digitStage
    BookData.creation HeckeWeil.AR.productDisplAPI C04.Raster.firstDiagramThm Jet.localAPI
    rowLocal First.projectionAPI Sand.sandwichThm Join.Curve.WidthRank Jet.costsAPI
    Curve.RowAux.rowSplit_service First.koszul

theorem Join.Carpet.RealizationTheory : Carpet.RealizationTheory :=
  from_providers Carpet.realizationService Carpet.simulationTheory Builder.whiskering_available
    Sheet.Abel.theory Sheet.freeReplacement Envelope.available Coh.SF.strictifier
    Chart.freeTheory

theorem Join.Coh.ComparisonTheory : Coh.ComparisonTheory :=
  from_providers Coh.Comparison.theory Coh.genericViaTheory Sheet.abelUpToTheory
    Sheet.Abel.theory Carpet.simulationTheory Builder.whiskering_available Envelope.transports
    Coh.SF.strictifier

theorem Join.Coh.Limit.Theory.{u} : Coh.Limit.Theory.{u} :=
  from_providers Coh.Limit.theory Coh.Ultra.fractionTheory Coh.Ultra.cutTheory
    Coh.Ultra.ArrowProofs.arrowTheory Coh.Ultra.PlaceProofs.placeTheory Coh.Ultra.formTheory
    Envelope.available Sheet.Abel.theory Coh.SF.strictifier Chart.freeTheory
    Sheet.freeReplacement Coh.chartTheory

theorem Join.SlotTheory : SlotTheory :=
  from_providers provideSlotTheory C04.Engine.engineThm

theorem Join.PhaseRF.KernelTheory : PhaseRF.KernelTheory :=
  from_providers PhaseRF.kernelTheory Join.SlotTheory PhaseRF.localTheory

theorem Join.PhaseRF.PrSlotTheory : PhaseRF.PrSlotTheory :=
  from_providers PhaseRF.prSlotTheory Join.PhaseRF.KernelTheory

theorem Join.ST.UpgradeService : @ST.UpgradeService Coh.Place.Evaluation.eval :=
  from_providers ST.upgrade Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory
    Join.PhaseRF.PrSlotTheory ST.cheapProof Join.SlotTheory

theorem Join.C08.CoreTheory : C08.CoreTheory :=
  from_providers C08.CoreTasks.coreTheory Rotor.atlas_task Rotor.passage_provider
    Rotor.audit_task actionTask Rotor.FusionProof.provide Rotor.KernelProof.provide
    Rotor.GainProof.provide C08.CoreTasks.focus

theorem Join.C08.StarTheory.{u} : C08.StarTheory.{u} :=
  from_providers C08.starTheory tensorPressureTheory algebraTheory Join.C08.CoreTheory
    C08.sectionTheory C08.rectangleTheory C08.optimizerTheory C09.SoftHard.service

theorem Join.C08.PriceTheory : C08.PriceTheory :=
  from_providers C08.priceTheory algebraTheory Join.C08.CoreTheory C08.sectionTheory
    tensorPressureTheory Join.C08.StarTheory

theorem Join.C08.PhasePriceTheory : @C08.PhasePriceTheory Coh.Place.Evaluation.eval :=
  from_providers C08.phasePriceTheory Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory
    PhaseRF.inputThm PhaseRF.localTheory Join.SlotTheory Join.ST.UpgradeService
    Join.C08.CoreTheory Join.C08.PriceTheory

theorem Join.RestrictionTheory : RestrictionTheory :=
  from_providers restrictionTheory rfTransport rTheory Join.SlotTheory provideSlotAffine
    Coh.kdTheory Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory Join.ST.UpgradeService
    Join.C08.PhasePriceTheory

theorem Join.JetLaw : JetLaw :=
  from_providers JetProof.provideJetLaw Join.JetRowThm rowContact bandStack cubeLaw Join.Unary
    jetDivision Curve.BandChange.basis Curve.Lattes.api rowLocal

theorem Join.Coh.Limit.DiagTheory.{u} : Coh.Limit.DiagTheory.{u} :=
  from_providers Coh.Limit.diagTheory Coh.Strong.buildTheory Envelope.transports
    Sheet.Abel.theory Coh.SF.strictifier

theorem Join.Coh.ReturnTheory.{u} : Coh.ReturnTheory.{u} :=
  from_providers Coh.provideReturnTheory Coh.provideConstSpect Sheet.upTheory
    Join.Coh.Limit.Theory Join.Coh.Limit.DiagTheory

theorem Join.C04.Construction : C04.Construction :=
  from_providers C04.construction Curve.packetFields Join.HW.AR.RecognitionAPI
    Join.C04.PairSupply C04.Lift.receive_service C04.Lift.receiveComponent_service
    C03.Casting.theory C03.Casting.patternTheory HeckeWeil.AR.cutAPI C02.Cell.exactTheory
    HeckeWeil.G.Stage.gridTheory C03.Casting.assembly Carpet.Win.theory Carpet.Win.existence
    Carpet.Win.closedness Carpet.conditioning Carpet.peeling Join.Carpet.RealizationTheory
    Coh.prove_freshness C03.Casting.specTheory Graph.castGoal Graph.decode Coh.calibrateLit
    BookData.casting HeckeWeil.AR.strikeAPI Sep.casting_proof HeckeWeil.AR.scoreAPI
    HeckeWeil.AR.rescaleAPI Coh.coordTheory Coh.provideTrim Coh.Alias.provideAliasTheory
    Join.Coh.ComparisonTheory Coh.SF.strictifier Coh.Alias.provideBase Sheet.freeReplacement
    Coh.Alias.reflection Coh.Alias.spectators Coh.provide_weakTrim Coh.provide_hull
    Sheet.upTheory Join.Coh.Limit.Theory Sep.keepLimit Sep.transfer_proof Sep.upTransfer_proof
    BookData.compact BookData.keep C04.FA.assembly C04.FA.Folner.providePacer
    C04.FA.provideRipen C04.FA.Relay.provide C04.Lift.outer_service Join.RestrictionTheory
    C04.FA.harvest slotCompletion Join.SlotTheory C04.Recovery.provide
    C04.Diagonal.provideCriterion Join.JetLaw C04.Diagonal.Duo.provideDuo
    C04.Diagonal.Duo.provideForcing C04.Diagonal.provideAccounts C04.Diagonal.provideQuota
    C04.Diagonal.Duo.Panel.providePanelTheory C04.Diagonal.provideThreePoint
    C04.Diagonal.Kite.provideThinGain C04.Diagonal.provideArcTheory Coh.provideSaturation
    Coh.Ink.provideCompactness Positive.Theory.positiveLemma Join.Coh.ReturnTheory
    PacketRF.transport Sep.keep

theorem Join.LitMult.Arithmetic : LitMult.Arithmetic :=
  from_providers LitMult.arithmetic cubeLaw Join.Curve.WidthRank

theorem Join.WallDetTheory : WallDetTheory :=
  from_providers wall_det_theory wall_freeze_theory wall_ray_theory

theorem Join.PacketRF.Pricing : PacketRF.Pricing :=
  from_providers PacketRF.pricing Join.SlotTheory PacketRF.shortening wall_theory
    Join.WallDetTheory

theorem Join.C05.Coupling : @C05.Coupling Sheet.upTheory :=
  from_providers C05.coupling Sheet.upTheory C05.collapseProof C05.iteration C05.Couple.finish
    C05.Couple.asymptote C05.Couple.split_service C05.Grid.sectionsTheory
    C05.Grid.volumeTheory C05.Couple.atomAPI C05.Couple.volumeDensity C05.Couple.finiteWitness
    C05.Couple.ledger C05.scoreDetection C05.Couple.shear C05.Couple.condition
    C05.Couple.flatness C05.Couple.collapse C05.worldTransport C05.gridExtraction
    C05.Four.positiveScore C05.GridLaw.cloud_service C05.GridLaw.deficit_service
    C05.Realize.production C05.Law.assemble C05.Law.tools Orchard.swing Orchard.dynamics
    Orchard.retention clearanceProof Orchard.energyInput Energy.advancedEI
    FrameBridge.extraction FrameBridge.transport FrameBridge.attainment FrameBridge.gap
    FrameBridge.zoom Energy.gradedEI FrameBridge.sharp Frames.frames C05.Post.Cult.cultivation
    C05.Post.appending C05.Post.variation C05.Realize.develop C05.Realize.exposure
    C05.Sat.saturation C05.Realize.focusSpec MRP.Initial.initialSeed MRP.Initial.plotting
    MRP.Initial.tapeTerms MRP.recordLaws MRP.recordEstimate MRP.projection MRP.recordSelection
    C05.Generation.worldGeneration wall_freeze_theory wall_ray_theory Permutations.permService
    C05.preparation Sep.transfer_proof

theorem Join.C06.Transfer.MachineTheory : @C06.Transfer.MachineTheory Sheet.upTheory :=
  from_providers C06.Transfer.machineTheory Sheet.upTheory Join.Coh.Limit.Theory
    Join.Coh.Limit.DiagTheory Join.Coh.ReturnTheory Coh.coordTheory rLimitTheory
    Join.RestrictionTheory rfUITheory slotCompletion Join.SlotTheory Coh.kdTheory
    Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory Join.ST.UpgradeService
    Join.C08.PhasePriceTheory Join.JetLaw PacketRF.transport Join.PacketRF.Pricing

theorem Join.Pen.Laws : Pen.Laws :=
  from_providers Pen.laws Pen.steps

theorem Join.UnaryDeck : UnaryDeck :=
  from_providers unaryDeck unaryShifts Curve.thetaPositive cubeLaw AG.cohigher Join.UnaryCover
    unaryStable unaryStableInput jetDivision Join.Unary

theorem Join.Coh.HorizontalAPI : Coh.HorizontalAPI :=
  from_providers HFrame.horizontalAPI Curve.proveFrameAPI Curve.BandChange.basis
    Curve.Lattes.api Join.Curve.WidthRank cubeLaw Join.UnaryCover Join.UnaryDeck HFrame.kit

theorem Join.Tower.BaseMultAPI : Tower.BaseMultAPI :=
  from_providers LitMult.baseMultAPI cubeLaw Join.Curve.WidthRank

theorem Join.Coh.MarkerAPI : Coh.MarkerAPI :=
  from_providers HFrame.MarkerProof.markerAPI Join.Coh.HorizontalAPI HFrame.kit
    Curve.proveFrameAPI Curve.BandChange.basis Curve.Lattes.api Join.Curve.WidthRank cubeLaw
    Join.UnaryCover Join.UnaryDeck Join.LitMult.Arithmetic LitKernel.pencil
    Curve.Kernel.widthKernel Join.Curve.RR AG.Kernel.divLES Join.Tower.BaseMultAPI

theorem Join.VMark.JointTheory : VMark.JointTheory :=
  from_providers VMark.jointTheory Join.Pen.Laws Join.Coh.MarkerAPI

theorem Join.LitMult.WallGeometry : LitMult.WallGeometry :=
  from_providers LitKernel.wallGeometry cubeLaw Join.Curve.RR AG.Kernel.divLES
    Join.LitMult.Arithmetic LitKernel.pencil Curve.Kernel.widthKernel

theorem Join.Coh.HWallsAPI : Coh.HWallsAPI :=
  from_providers Coh.hwallsAPI Join.Coh.HorizontalAPI Join.LitMult.Arithmetic
    Join.LitMult.WallGeometry Join.WallDetTheory

theorem Join.Coh.HJetAPI : Coh.HJetAPI :=
  from_providers Coh.hJetAPI Join.LitMult.Arithmetic Join.LitMult.WallGeometry
    Join.Tower.BaseMultAPI Join.Coh.MarkerAPI HFrame.axisImageAPI Curve.proveFrameAPI
    Curve.BandChange.basis Curve.Lattes.api Join.Curve.WidthRank cubeLaw Join.UnaryCover
    Join.UnaryDeck HFrame.kit jetDivision Join.JetRowThm Join.Coh.HWallsAPI Join.JetLaw

theorem Join.Coh.JetShortenAPI : Coh.JetShortenAPI :=
  from_providers Coh.jetShortenAPI Join.LitMult.Arithmetic Join.JetLaw Join.Coh.MarkerAPI
    Join.Coh.HJetAPI Join.Coh.HWallsAPI

theorem Join.Cones.LoomTheory : Cones.LoomTheory :=
  from_providers Cones.loomTheory Join.PacketRF.Pricing Join.Coh.HorizontalAPI Join.Coh.HJetAPI
    Join.Coh.JetShortenAPI Cones.Reed.provide Join.Coh.HWallsAPI Cones.threadTheory

theorem Join.VMark.PECTheory : VMark.PECTheory :=
  from_providers VMark.Paint.theory Join.VMark.JointTheory Join.Coh.MarkerAPI
    Join.Cones.LoomTheory Join.Coh.HJetAPI Join.Coh.HWallsAPI Join.Tower.BaseMultAPI
    Join.LitMult.Arithmetic Join.Pen.Laws Cones.pairedThm

theorem Join.SplittingTheory : SplittingTheory :=
  from_providers Split.splittingTheory Split.genTheory Split.backTheory
    Split.Round.compactTheory Sheet.upTheory Join.Coh.Limit.Theory Join.Coh.Limit.DiagTheory
    Join.Coh.ReturnTheory Split.baseTheory Split.gameTheory Split.keepTheory Split.viewTheory
    Split.sightTheory Split.retentionTheory Join.Coh.ComparisonTheory
    Join.Carpet.RealizationTheory Coh.prove_freshness

theorem Join.C06.Stage : C06.Stage :=
  from_providers C06.stage Sheet.upTheory Coh.nSatTheory Join.Coh.Limit.Theory
    Join.Coh.Limit.DiagTheory Join.Coh.ReturnTheory C05.couplingInputTheory Join.UnaryCover
    Join.LitMult.Arithmetic Curve.Kernel.widthKernel Join.Curve.RR cubeLaw AG.Kernel.divLES
    Join.Curve.WidthRank C06.Transfer.by_rounds C06.Transfer.promotion C06.Transfer.supplier
    C06.PP.tensor_theory Sheet.Abel.theory Builder.whiskering_available C06.Transfer.studio
    C06.Transfer.sight C06.Transfer.casting PacketRF.transport Join.JetLaw Join.WallDetTheory
    C06.Transfer.foundation C06.Transfer.propagation Join.PacketRF.Pricing
    C06.Transfer.Grading.service wall_theory C06.Transfer.use_press
    Join.C05.Coupling C06.Diagonal.first wall_freeze_theory wall_ray_theory
    Join.C06.Transfer.MachineTheory C06.Transfer.optimize C06.Transfer.seed
    C06.Transfer.cashCompact C06.Transfer.exit C06.Diagonal.second PacketRF.shortening
    PacketRF.vMarkSeed Join.Pen.Laws Paired.proveTheory Paired.proveLast Pen.steps
    Paired.provePlay Paired.Stage.proveTheory Join.VMark.JointTheory Join.VMark.PECTheory
    SecondDiff.twoPair Join.Cones.LoomTheory Cones.pairedThm Join.Tower.BaseMultAPI
    Join.Coh.MarkerAPI Join.Coh.HJetAPI Join.Coh.HorizontalAPI Join.SlotTheory
    Paired.proveClearTheory Paired.proveAntiTheory Coh.Place.Evaluation.eval Join.Coh.HWallsAPI
    Join.SplittingTheory Ori.orientation Ori.alignTheory SF.Frame.theory SF.Frame.joinTheory
    SF.jointTheory Ori.singleClosure Ori.synthesisTheory Ori.pdClosure Pen.wordService

theorem Join.PhaseV.MaskTheory : PhaseV.MaskTheory :=
  from_providers PhaseV.maskTheory Join.Pen.Laws Cones.pairedThm Join.Coh.HJetAPI
    Join.Coh.HorizontalAPI Join.VMark.JointTheory Join.VMark.PECTheory

theorem Join.Trials.BatchService : Trials.BatchService :=
  from_providers Trials.batchService Trials.motionLaw Join.Coh.HorizontalAPI
    Join.Cones.LoomTheory Trials.Kit.displayLaw Trials.Kit.frameLaw Join.VMark.JointTheory
    Join.Coh.MarkerAPI Join.Pen.Laws Join.VMark.PECTheory Trials.Kit.fusionLaw Join.Coh.HJetAPI
    Trials.Kit.ratesLaw Eul.gramTheory SecondDiff.twoPair Pen.steps Cones.pairedThm
    Join.LitMult.Arithmetic Join.Tower.BaseMultAPI Join.JetLaw Join.PacketRF.Pricing
    Trials.Kit.naturalLaw Trials.Kit.priceLaw Cones.CostProof.provide Join.SlotTheory
    Switch.service PacketRF.RetrofitProof.provide PacketRF.shortening wall_theory
    Join.WallDetTheory Coh.feeTheory Trials.Kit.signalLaw
    Join.PhaseV.MaskTheory

theorem Join.PhaseRF.PushThm : @PhaseRF.PushThm Coh.Place.Evaluation.eval :=
  from_providers PhaseRF.pushService Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory
    PhaseRF.moveTheory tensorPressureTheory

theorem Join.C07.Stage : @C07.Stage Coh.Place.Evaluation.eval :=
  from_providers C07.stage Coh.Place.Evaluation.eval Trials.Rig.rawThm Trials.Rig.supplyThm
    Join.Trials.BatchService C06.Transfer.unfreeze Sheet.upTheory
    Join.C06.Transfer.MachineTheory PacketRF.transport Join.JetLaw PacketRF.vMarkSeed
    Join.Pen.Laws Join.WallDetTheory PacketRF.shortening wall_theory
    Trials.Rig.builtThm Trials.Rig.readThm Trials.provideDecoder Trials.Rig.calibrationThm
    PhaseV.provideCalibrationTheory Join.PhaseV.MaskTheory Eul.gramTheory Trials.Rig.loopThm
    PhaseRF.moveTheory PhaseRF.localTheory PhaseRF.bridgeTheory Trials.separation
    Join.PhaseRF.KernelTheory Join.SlotTheory Join.PhaseRF.PrSlotTheory Braid.crossingTheory
    Braid.HTriple.horizontalTheory Join.Coh.MarkerAPI Join.Coh.HWallsAPI Join.Tower.BaseMultAPI
    Join.LitMult.Arithmetic Coh.Place.Evaluation.evalFlat Join.Coh.HJetAPI Braid.benchTheory
    Braid.priceTheory Join.VMark.JointTheory Join.VMark.PECTheory Braid.Setup.Pin.verticalTheory
    VMark.verticalTheory Pen.steps Braid.motor PhaseRF.support_service PhaseV.RebaseTheory.built
    Rot.unaryTheory Coh.nSatTheory Join.Coh.Limit.Theory Join.Coh.Limit.DiagTheory
    Join.Coh.ReturnTheory Rot.rfRotation PhaseV.Move.spectator PhaseV.Move.operation
    ST.Coset.provide ST.cheapProof Join.ST.UpgradeService ST.finish Join.PhaseRF.PushThm
    rfTransport

private theorem haarTraces [EvalTheory] [Tower.Existence] [C04.Construction]
    [C06.Stage] [C07.Stage]
    [C08.PhasePriceTheory] [C08.PriceTheory] [PhaseRF.CollisionThm] :
    RankCircuits.HW.HaarTraces := by
  classical
  intro E
  obtain ⟨T, rfl, _, _, ⟨_⟩⟩ := Tower.exists_tower E

  -- One system for both colors.
  let s : Finset Curve := {T.E, Curve.aux}
  have mem (h : Color) : h.curve T.E ∈ s := by cases h <;> simp [s]
  obtain ⟨P, W, _, _, _, _, _, _, _, _, sep, packet⟩ :=
    C04.Construction.simultaneous s ⟨_, mem .E⟩
  obtain ⟨⟨Y, hY, tag⟩, K, hK, supply⟩ :=
    C06.Stage.build T W P sep (fun h => packet _ (mem h))

  -- Phases with common rotation.
  have primes := fun h => (packet _ (mem h)).1
  have input : C07.Input P Y K := ⟨primes, hY, tag, hK, supply⟩
  obtain ⟨G, R, _, haar, trc, ready, _⟩ := C07.Stage.build input
  have := ready.toPrefull.hasTapes
  have := Rotation.rotor_law haar
  exact ⟨_, G, ⟨R, _, _, PhaseRF.CollisionThm.collision ready,
    C09.scaling R.rotor.price ready.toPrefull.h_eq_price⟩, haar, trc⟩

public theorem Join.arithmetic : RankCircuits.Arithmetic :=
  EllipticRank.arithmetic (@haarTraces Coh.Place.Evaluation.eval
    (@Tower.Construction.existence cubeLaw Join.UnaryCover Join.Curve.WidthRank)
    Join.C04.Construction Join.C06.Stage Join.C07.Stage
    Join.C08.PhasePriceTheory Join.C08.PriceTheory
    (@PhaseRF.collisionThm Coh.Place.Evaluation.eval Join.PhaseRF.KernelTheory
       Join.PhaseRF.PrSlotTheory PhaseRF.localTheory Join.SlotTheory))

theorem Join.Diag.Pack.Theory.{u} : Diag.Pack.Theory.{u} :=
  from_providers Diag.Pack.theory Coh.chartTheory

theorem Join.Diag.BareTheory.{u} : Diag.BareTheory.{u} :=
  from_providers Diag.BareProof.bareTheory Coh.chartTheory Join.Diag.Pack.Theory
    Diag.provideSlide

theorem Join.C10.Spine : @C10.Spine Sheet.upTheory :=
  from_providers C10.spine Sheet.upTheory C10.queryService C10.Kernel.service C10.Sweep.service
    C10.PP.theory C10.Room.signalStep tensorPressureTheory C10.Room.recoveryStep
    C10.firstVarService C10.Wing.rotorService C10.returnService C10.wingLiftService
    C10.recoveryService C10.freezeService C10.endpointService C10.varService
    C10.Isle.provideSites C10.slotTheory Join.Coh.Limit.Theory Diag.outerTheorem
    Join.Diag.Pack.Theory C10.makeLens Coh.Limit.FlattenProof.flattenTheory Join.Diag.BareTheory
    C10.makeBatch C10.inking C10.hasCollages Coh.chartTheory C10.Close.closeBatches
    C10.hasPortfolios C10.Geo.Seed.hasTowers Diag.flatTheory C10.harnessTheory C10.platen
    C10.Spectator.service C10.gatewayService C10.Transfer.intervalTheorems C10.assembly
    Variation.matcher Variation.auditBound Variation.variational Variation.knotTheorem
    Variation.finiteBalance Energy.advancedEI Variation.calc_service Variation.amplification
    C11.StageA.goodStep C11.WordGrid.install_service C11.Choose.selection MRP.recordLaws
    MRP.recordEstimate MRP.projection MRP.recordSelection HasPerm.mapService
    C11.GridRich.gridRich_service

theorem Join.C11EC.CodeFacts : C11EC.CodeFacts :=
  from_providers C11EC.provide_codeFacts AG.cohigher Curve.thetaPositive Join.Curve.RR cubeLaw
    unaryRR Join.Unary jetDivision Join.UnaryDeck

theorem Join.C11.DeltaQuad : C11.DeltaQuad :=
  from_providers C11.Grid.provide_deltaQuad C11.surfaceTheorem Join.C11EC.CodeFacts C11.clamp

theorem Join.C11EC.PathFacts : C11EC.PathFacts :=
  from_providers C11EC.provide_pathFacts AG.cohigher Curve.thetaPositive Join.Curve.RR cubeLaw
    unaryRR Join.Unary jetDivision

theorem Join.C11.AtoB : C11.AtoB :=
  from_providers C11.CAL.calibrated C11.CAL.planes C11.sectionBasic Join.C11EC.CodeFacts
    Join.C11.DeltaQuad C11.CAL.supply C11.CAL.Pencil.select C11.sectionPencil clearanceProof
    C11.jointEI_proof Deg.compareGrade C11.Grid.provide_sectionEI C11.surfaceTheorem C11.clamp
    C11.Grid.provide_sectionEval FrameBridge.extraction FrameBridge.transport
    FrameBridge.attainment FrameBridge.gap FrameBridge.zoom Energy.gradedEI FrameBridge.sharp
    Frames.frames C11.CAL.products C11.sectionProduct C11.Grid.provide_deltaCalls C11.prefixCell
    C11.CAL.Market.closing C11.CAL.launch C11.Projection.initialGauge Join.C11EC.PathFacts
    C11EC.coverFacts cubeLaw Join.Unary Join.UnaryDeck C11.sectionInterval

theorem Join.C11.Stage : C11.Stage :=
  from_providers C11.stage C11.installer Join.Coh.Limit.Theory
    Coh.Limit.FlattenProof.flattenTheory Diag.flatTheory Join.Diag.Pack.Theory C11.guardService
    Deg.compareGrade Join.C11.AtoB C11.Build.bToC C11.Build.sequence C11.powerService
    C11.powerGradeService Chart.freeTheory Energy.gradedEI Sheet.upTheory C11.powerRealProvider
    Join.Diag.BareTheory Deg.provideCompareSheet Coh.chartTheory Realize.splitService
    Diag.Padding.padTheory C11.Plane.verticalTask Deg.matrixLimitService C11.Build.horizontal
    Deg.compareLimit_service Deg.provideCompareCalls Realize.Pad.padLimitService
    C11.Build.sealTask C11.gradeStep_service C11.opStepTheorem C11.assign_theorem
    C11.CoupledPlane.api Label.ColumnShift.proof C11.XY.unaryService C11.GaugeOp.secService
    Join.C11EC.PathFacts Join.C11EC.CodeFacts cubeLaw
    C11.Op.minimalService C11.Op.liftService C11EC.provide_ampleFacts AG.cohigher
    Curve.thetaPositive C11.XY.readingService C11.cToE C11.Spectrum.spectrum_service
    C11.Spectrum.pureTheorem C11.Spectrum.strongTheory C11.HiddenEI.supply
    C11.Spectrum.massTheorem C11.Spectrum.singleTheorem C11.Spectrum.transparency
    C11.Spectrum.Split.solution Label.Scored.apiService Label.Scored.chartService
    Label.Sandwich.sandwichService C11.Moment.momentTheorem C11.Moment.probe_theorem
    C11.Moment.Chamber.chamber_service C11.Moment.passageTheorem C11EC.provide_incidenceFacts
    Join.Curve.RR unaryRR C11.Moment.evaluator C11.Moment.corridorProvider
    C11.Moment.Trial.assayService C11.Cost.bound Label.Scored.energyService C11.Album.fromDToE
    C11.Album.cylinderTheorem C11.Gram.proveThin C11.Ferry.paletteProvider tensorPressureTheory
    C11.Ferry.bridge C11.Ferry.land

theorem Join.C12.Stage : C12.Stage :=
  from_providers C12.stage C12.calibration C12.CalBase.refineThm Join.Diag.Pack.Theory
    tensorPressureTheory Diag.outerTheorem C12.CalBase.condition C12.CalBase.calibrate
    C12.CalBase.gauges cubeLaw C12.CalBase.rigidity C12.CalBase.padding Join.Diag.BareTheory
    Coh.chartTheory C12.CalBase.specialization C12.CalBase.evaluation Join.Pen.Laws
    Pen.familyService C12.CalBase.bake Diag.flatTheory Diag.bakeTheory C12.Axes.synthesis
    C12.Desk.theorem_diagonal Eul.gramTheory Renew.extensionTheory Renew.seatTheory
    Renew.mixedTheory Renew.liftTheory Diag.provideRight Renew.providePrep
    Diag.Padding.padTheory Renew.abilityTheory Renew.hatTheory Coh.Place.Evaluation.eval
    Join.ST.UpgradeService Join.PhaseRF.KernelTheory Join.PhaseRF.PrSlotTheory PhaseRF.inputThm
    PhaseRF.localTheory Join.SlotTheory Join.C08.CoreTheory C08.sectionTheory
    Join.C08.PhasePriceTheory C08.sectionDiagTheory Join.C08.PriceTheory algebraTheory
    Renew.StableProof.stableRankTheory Renew.rawTheory rfUITheory slotCompletion Coh.kdTheory
    Renew.buildMatchTheory Renew.gearTheory Join.PhaseRF.PushThm

theorem Join.Sheet.BackAPI : Sheet.BackAPI :=
  from_providers Sheet.BackAPI.proved Builder.mirrorExists

theorem Join.Mix.PacketAPI : Mix.PacketAPI :=
  from_providers Mix.packetAPI Join.LitMult.Arithmetic Join.Sheet.BackAPI

theorem Join.Mix.MarkerAPI : Mix.MarkerAPI :=
  from_providers Mix.markerAPI Join.Coh.HJetAPI Join.Coh.HorizontalAPI Join.Mix.PacketAPI
    Join.LitMult.Arithmetic

theorem Join.PhaseV.ProfileTheory : PhaseV.ProfileTheory :=
  from_providers PhaseV.profileTheory Join.Pen.Laws Eul.gramTheory Join.VMark.JointTheory
    Join.VMark.PECTheory Join.PhaseV.MaskTheory Join.PhaseRF.KernelTheory

theorem Join.C13.Stage : C13.Stage :=
  from_providers C13.stage Mix.seedService Mix.construction Join.Coh.MarkerAPI
    Join.Tower.BaseMultAPI Join.Pen.Laws Pen.wordService Join.Coh.HorizontalAPI
    Mix.EnergySlope.energyService Pen.steps Mix.transferAPI C13.Match.comparison
    Join.LitMult.Arithmetic Join.Coh.HWallsAPI C13.translate C13.Trial.finish
    C13.Opening.openBank provideSlotAffine Join.SlotTheory rfTransport PacketRF.transport
    Join.JetLaw Join.PacketRF.Pricing PacketRF.RetrofitProof.provide PacketRF.shortening
    wall_theory Join.WallDetTheory VMark.verticalTheory Join.VMark.JointTheory
    Join.VMark.PECTheory C13.Center.provide C13.Trial.geometry Join.Cones.LoomTheory
    Join.Mix.MarkerAPI Join.Mix.PacketAPI Mix.displaceAPI Join.Sheet.BackAPI C13.Trial.shipping
    C13.Cube.DeckBuild.deal C13.Cube.Grading.grade Coh.Place.Evaluation.eval
    C13.Calibration.transferService Eul.gramTheory C13.Cube.Grading.tilingTheory
    Join.C08.PriceTheory Join.C08.PhasePriceTheory Join.PhaseRF.KernelTheory
    Join.PhaseRF.PushThm C13.Cube.Grading.seedTheory Join.PhaseV.ProfileTheory
    C13.Calibration.Dawn.dawnTheory C13.Calibration.Dawn.formTheory
    C13.Calibration.Dawn.comparisonTheory Join.Coh.HJetAPI C13.Calibration.pixelService
    C13.Cube.Grading.sproutTheory Join.PhaseRF.PrSlotTheory Pen.familyService
    C13.Conservation.singleService C13.Conservation.ruleService
    C13.Conservation.expansionService C13.Conservation.energyService
    C13.Conservation.tensorService C13.Conservation.pairingService C13.Conservation.jointService
    C13.Trial.boxing C13.Trial.receiving C13.Trial.numeric Cones.CostProof.provide
    Switch.service Cones.pairedThm Coh.feeTheory C13.Amp.provide C13.Vertical.serviceProof
    PhaseV.Move.operation PhaseRF.moveTheory Join.PhaseV.MaskTheory

theorem Join.Coh.BackLocal : Coh.BackLocal :=
  from_providers Coh.BackLocal.proved Join.Sheet.BackAPI

theorem Join.C14.DrumAPI : C14.DrumAPI :=
  from_providers C14.drumAPI Join.Sheet.BackAPI Join.Coh.BackLocal Join.SlotTheory

theorem Join.C14.StageExit : C14.StageExit :=
  from_providers C14.Stage.assembly C14.Duo.api Join.Sheet.BackAPI Join.C14.DrumAPI
    C14.Duo.paired Cones.pairedThm C14.Packets.providePacketAPI Join.Coh.BackLocal
    C14.Terrain.shale C14.Terrain.climb C14.Stage.Shelf.supply Join.Mix.PacketAPI
    Join.Mix.MarkerAPI Mix.displaceAPI C13.Match.comparison Pen.steps Join.JetLaw
    Coh.Folding.affordableAPI Join.Coh.JetShortenAPI Coh.Book.encAPI HeckeWeil.AR.strikeAPI
    JetProof.provideBeacon Join.JetRowThm Peak.peaks cubeLaw unaryStable unaryStableInput
    jetDivision Join.Unary Join.UnaryCover Curve.BandChange.basis Curve.Lattes.api
    C14.Beacon.lit Coh.Folding.arch C14.Beacon.flame C14.Beacon.seeds C14.stabilize

theorem Join.Mix.AlignAPI : Mix.AlignAPI :=
  from_providers alignAPI Join.Sheet.BackAPI Join.LitMult.Arithmetic LitKernel.singleWall
    Join.Curve.RR AG.Kernel.divLES LitKernel.pencil Curve.Kernel.widthKernel cubeLaw

theorem Join.C15.Stage : C15.Stage :=
  from_providers C15.stage Mix.Restoration.restoration Pen.steps Join.Sheet.BackAPI
    C14.Detect.conclusion Coh.Book.encAPI HeckeWeil.AR.strikeAPI Join.C14.StageExit
    C14.Ridge.Wind.simultaneous Join.Coh.BackLocal Join.C14.DrumAPI C14.oneTag
    C14.Ridge.Wind.ridgePack C14.Drum.reception C14.finiteSurvival C14.Reel.entropy
    C14.Drum.tapeComparison C14.Drum.Lifting.liftBound C14.collision C14.shelf_collision
    C14.Crash.Arena.impact ShaFiniteness.Thermal.packing C14.Detect.readout
    C14.Detect.echoTheory C14.Detect.interference Join.Mix.PacketAPI Join.LitMult.Arithmetic
    LitKernel.Detect.kernel cubeLaw Join.Curve.RR AG.Kernel.divLES Join.Coh.HWallsAPI
    Join.WallDetTheory Join.Mix.MarkerAPI Join.Coh.JetShortenAPI C14.Detect.resonance
    Mix.shearAPI Join.Coh.MarkerAPI Join.Pen.Laws Mix.propagationThm Coh.prove_flagLattice
    Join.Mix.AlignAPI Join.LitMult.WallGeometry Compare.providesComparison
    Compare.BeamAux.beamService C14.Duo.api Cones.pairedThm C14.Packets.providePacketAPI
    C14.Drum.oneTest Compare.provideHorizontal Mix.provideSupport C15.Endpoint.independence
    C15.Endpoint.splitting C15.Endpoint.Axis.axisPatch Join.Tower.BaseMultAPI
    LitKernel.Endpoint.rectangle Join.Unary jetDivision C15.Endpoint.descent

public theorem Join.LowerShort : LowerShort :=
  from_providers Spine.lowerShort Sheet.upTheory Coh.Place.Evaluation.eval
    Tower.Construction.existence cubeLaw Join.UnaryCover Join.Curve.WidthRank
    Join.C04.Construction Join.C06.Stage Join.C07.Stage C09.stage Join.C08.PhasePriceTheory
    Join.C08.PriceTheory PhaseRF.collisionThm Join.PhaseRF.KernelTheory
    Join.PhaseRF.PrSlotTheory PhaseRF.localTheory Join.SlotTheory rational_line
    C09.Energy.numeric C09.Weaver.service C09.Masks.service Coh.Pan.theory Join.Coh.Limit.Theory
    Join.Coh.Limit.DiagTheory Join.Coh.ReturnTheory Coh.nSatTheory Join.C08.CoreTheory
    C08.sectionTheory tensorPressureTheory algebraTheory C08.rectangleTheory Join.C08.StarTheory
    C09.SoftHard.service C09.Weaver.Formula.baseService C09.lawServiceProof
    C09.Sky.matrixServiceProof C09.Sky.finish C09.Sky.middleServiceProof C10.Room.service
    C10.Room.leafService C10.Calib.provide C10.Sweep.service Join.C10.Spine Join.C11.Stage
    C12.installer Coh.Limit.FlattenProof.flattenTheory Coh.coordTheory Join.C12.Stage
    Join.C13.Stage Join.C15.Stage Permutations.permService Join.RestrictionTheory
    Join.PhaseRF.PushThm BookData.keep Coh.IsoSatProof.serviceProof Split.spine Split.theory
    C08.Approx.Polarize.split C08.Approx.comm Split.venue_provider Join.SplittingTheory
    C08.optimizerTheory padTheory C08.persistence

end OAI.NumberTheory.BSD.RADCOM
