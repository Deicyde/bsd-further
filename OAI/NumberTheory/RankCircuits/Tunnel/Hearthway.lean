/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Tunnel.Kiln
public import OAI.NumberTheory.RankCircuits.Backpost.Tube

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth
set_option synthInstance.maxSize 4096

namespace Arena.Tube
variable {g : Scale} {A B : Arena g} {V : A.Obj} {W : B.Obj} (t : Tube V W)

def OpenEnd (x : V.Pt) := t.Link x (t.ship x)

theorem open_end (x) : t.OpenEnd x ↔ ∃ y, t.Link x y := by
  simp [OpenEnd,t.link_iff]

theorem open_kiln : Kiln t.OpenEnd := by
  have e : t.OpenEnd = fun x => t.envelope.D x = 0 := by
    ext x; simp [OpenEnd,t.link_iff]
  rw [e]
  refine t.envelope.D.kiln (fun x h a => ?_)
  exact ((t.link_iff ..).mp ((t.link x h).smul a)).1

theorem transport_kiln {p : W.Pt → Prop} (K : Kiln p) :
    Kiln fun x => t.Link x (t.ship x) ∧ p (t.ship x) := by
  have enough {x y} (l : t.Link x y) (h : p y) :
      t.Link x (t.ship x) ∧ p (t.ship x) := by
    rw [((t.link_iff ..).mp l).2]; exact ⟨l,h⟩
  constructor
  · exact fun _ => enough (t.const _) (K.const _)
  · exact fun x y => enough (x.1.add y.1) (K.add x.2 y.2)
  · exact fun x _ => enough (x.1.smul _) (K.smul x.2 _)
  intro I _ x r a lx lr la m h
  have l : ∀ i, a i → t.Link (x i) (t.ship (x i)) :=
    t.open_kiln.stack _ _ _ lx lr la m fun i u => (h i u).imp And.left id
  refine fun i u => ⟨l i u, K.stack (fun j => t.ship (x j)) _ _ (by legal) lr la m ?_ i u⟩
  intro b v
  rcases h b v with k|⟨j,k,w,p,q,m,n,f,g,e⟩
  · exact .inl k.2
  right
  refine ⟨j,k,w,p,q,m,n,f,g,?_⟩
  rw [e]
  exact ((t.link_iff ..).mp ((l j p).seg (l k q) w)).2

end Arena.Tube
end OAI.NumberTheory.RankCircuits
