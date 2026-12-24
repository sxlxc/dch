module
public import DCH.Unified.Merger.TwoPhaseEngine.ClippedWritten
public import DCH.Unified.Merger.TwoPhaseEngine.SplitPending
import Mathlib.Tactic

/-! A split keeps the inherited descriptor and installs a ray with its
actual source vertices and exit record. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open PerturbCmp ColumnRay
open TieBookWrapper (Heap)
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {s t : State} {w : Word} {g h : Heap}
  {x : Data} {b : Bool} {τ : Params} {j : Job S T H} {i n : ℕ} {l r : ColumnRay.Shot}
  {c : PointCertificate S T H} {y z : SiteData} {q : PayloadQuery j.state j.a j.d}

def ContactAt (x : Data) (b : Bool) (e : BoundRec) :=
  e.vertex ∈ x.lane b ∧ e.kind = .equality ∧ ∀ l ∈ e.line,
    l.a ∈ x.lane (!b) ∧ l.b ∈ x.lane (!b) ∧ l.hitA = none ∧ l.hitB = none ∧ l.route = none

def EndAt (x : Data) (b : Bool) (e : BoundRec) :=
  ContactAt x b e ∨
    (e.kind = .established ∧ Access.Here (x.lane b) e ∧ Wing.RayData x (!b) e)

structure Referenced (x : Data) (b : Bool) (z : SiteData) : Prop where
  polarity : z.polarity = b
  span : z.inner.Sublist (x.lane b)
  lo : EndAt x b z.lo
  hi : EndAt x b z.hi
  keys : z.keys.Forall₂ (fun k v => v.virtual = false → k = v.point.pt.1) z.inner

theorem keys_of_candidate (canonical : z.keys = Candidate.keys z.inner) :
    z.keys.Forall₂ (fun k v => v.virtual = false → k = v.point.pt.1) z.inner := by
  rw [canonical]
  generalize z.inner = vs
  induction vs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (fun _ => rfl) ih

def References (x : Data) (b : Bool) (zs : List SiteData) :=
  ∀ z ∈ zs, Referenced x b z

def ReadyNames (x : Data) (b : Bool) (js : List (Job S T H)) :=
  ∀ j ∈ js, Referenced x b j.z

def Carries (x : Data) (b : Bool) (js : List (Job S T H)) (zs : List SiteData) :=
  ReadyNames x b js → References x b zs

theorem Parked.refs {stop : PayloadPause q}
    (park : Parked x b τ s t j w y stop) (seed : Referenced x b j.z) :
    Referenced x b y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := park
  exact ⟨seed.polarity,seed.span,seed.lo,seed.hi,seed.keys⟩

theorem Fork.refs (fork : Fork s t j w g n i l r)
    (west : Written h l true y) (east : Written h r false z)
    (seed : Referenced x b j.z)
    (named : Access.Here (x.lane b) y.hi ∧ Access.Here (x.lane b) z.lo)
    (one : Wing.RayData x (!b) y.hi) (two : Wing.RayData x (!b) z.lo) :
    Referenced x b y ∧ Referenced x b z := by
  obtain ⟨_,_,_,br,_⟩ := fork
  have left := (List.take_sublist (i+1) j.z.inner).trans seed.span
  have right := (List.drop_sublist i j.z.inner).trans seed.span
  rw [← br.xl] at left
  have rr : r.site.inner = j.z.inner.drop i := br.xr
  rw [← rr] at right
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := br.allocation
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := west
  obtain ⟨⟨_,_,_,rfl⟩,_⟩ := east
  exact ⟨⟨seed.polarity,left,seed.lo,.inr ⟨rfl,named.1,one⟩,List.forall₂_take (i+1) seed.keys⟩,
    ⟨seed.polarity,right,.inr ⟨rfl,named.2,two⟩,seed.hi,List.forall₂_drop i seed.keys⟩⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
