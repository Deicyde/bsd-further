/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Aero.Fare
public import OAI.NumberTheory.RankCircuits.Chip.Interface

/-! # A Chip engine for finite places -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero

namespace Inner
open Chip Spectrum Set Filter Topology
variable {S : Scene} {K L : Type} [Field K] [NormedField L]
  (d : Inner K L) (i : d.State S)
open Spool
variable {R α β : Type} (n : ℕ)

variable (r : d.Rep S)

def engine (hd : d.Nominal) (R : Type) : Engine S R d.σ where
  cost := d.fare r
  prod _ _ _ _ _ _ _ _ h _ _ := d.fare_prod r h
  pull _ _ _ _ _ e := d.fare_eq r (.of_forall fun _ _ => by rw [board_pull,play_link])
  mono _ _ _ h := d.fare_raw_le r fun i => by rw [map_add]; exact le_add_of_nonneg_right (d.raw_nn i h)
  mono_tap _ _ z p := d.fare_tap_mono r _ z p
  mono_split _ _ _ _ s hr hz := d.fare_split_mono r _ hr hz s
  free _ _ _ _ _ h := d.fare_eq r (.of_forall fun _ i => by rw [board,map_add (d.raw i),raw_record,(d.raw_hand i h).eq,board])
  convex ha _ _ _ hb _ _ _ _ hu h h' _ _ := d.fare_convex r hu ha hb h h'
  move _ _ _ _ _ h _ f := d.fare_raw_pay r _ ((r.good.step h).mul_const _) (fun i => d.raw_move i _ f _ _)
  copy _ _ F _ _ hs hr _ _ h := d.fare_raw_pay r _
    (((d.limit_width r F.apt (hs.mono hr)).sub (d.limit_width r F.apt hs)).mul_const _)
    (fun i => d.raw_copy i F.site hs hr h)
  mask_zero _ _ b := d.fare_mask_zero r _ b
  bit _ _ z := d.fare_bit r _ z
  sensor _ _ _ hm _ hr := d.fare_sensor r _ hm hr
  free_sensor _ _ _ hm _ h := d.fare_eq r (h.mono fun n hn i => by rw [d.board_free_sensor i n _ hm hn.1 hn.2])
  free_tap _ _ _ _ h := d.fare_free_tap r _ hd h
  tap _ _ _ _ _ _ h _ := d.fare_tap r _ h
  split _ _ _ _ hr hz _ _ _ h := d.fare_split r _ hr hz h
