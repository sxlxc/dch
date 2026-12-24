module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineCore.Crossing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Cross
open Overlay Historical Seeding Axis DisjointCoreFront
open Set
variable {S T : Finset Point} {G K : Finset Shortcut} {τ : Params} {A I : Inputs}
  {x : Data} {g base h f : Heap} {r : ℕ} {tab : IncidentTable}
  {d : Bool} {c : Columns} {z : SiteData} {o : OwnerRec}

abbrev Stu (A : Inputs) (d : Bool) := (A.side d).toFinset
abbrev Joint (A : Inputs) (d : Bool) := Turn (Stu A d) (Stu A (!d))
abbrev StripAt (τ : Params) (A : Inputs) (x : Data) (d : Bool) :=
  History.Pair τ (Stu A d) (Stu A (!d)) (x.family τ (!d)) (x.family τ d)
    (History.plain x d) (History.plain x (!d))

structure Model (τ : Params) (A I : Inputs) (x : Data) (c : Columns) : Prop where
  cert : BareCertificate τ A x
  pad : TieBookWrapper.Padded I A
  nest : ∃ p q, Rim.Nested A.left.toFinset A.right.toFinset p q
  shape : Shape τ A x c
  strip : ∀ d, Nonempty (StripAt τ A x d)

theorem model {n : Name} (logic : Logical x I ∅ n) :
    ∀ᶠ t in levels, ∀ A, Certificate t A x → Model t A I x (Axis.columns t A x) := by
  filter_upwards [logic.geometry,Axis.initial logic,seed_nested logic.legal,
    History.from_logical logic false,History.from_logical logic true] with t g sh nest a b A ca
  obtain ⟨pad,cert,_⟩ := g
  obtain rfl := same_input ca cert
  exact ⟨cert,pad,nest,sh _ cert,fun d => by cases d;exact b;exact a⟩

open Exchange (Record stored)
theorem cell_range {p q : SiteEnd S T G} {table : CandidateTable S} (cells : HeldSites table p q)
    {v : Record table T G} (m : v ∈ stored cells) :
    p.point.1 ≤ v.lo.point.1 ∧ v.hi.point.1 ≤ q.point.1 := by
  induction cells with
  | done => contradiction
  | step a more ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨le_rfl,cells_order more⟩
    exact ⟨a.order.1.le.trans (ih m).1,(ih m).2⟩

theorem Model.plain (m : Model τ A I x c) (mz : z ∈ spine x) (pol : z.polarity = d) :
    z ∈ History.plain x d := by rw [←m.shape.streams];simp [mz,pol]

theorem Model.band (m : Model τ A I x c) (mz : z ∈ spine x) (pol : z.polarity = d) :
    Below (Stu A d) (Stu A (!d)) (c.lo z) (c.hi z) := by
  obtain ⟨ps,eq,rows⟩ := History.realize (m.cert.directions d).archive
    (m.pad.legal.side_canonical (!d))
  have plain := m.plain mz pol
  have get {α β : Type} {R : α → β → Prop} {as bs} {b : β}
      (a : List.Forall₂ R as bs) (n : b ∈ bs) : ∃ u ∈ as, R u b := by
    induction a with
    | nil => contradiction
    | cons h _ ih =>
      rcases List.mem_cons.mp n with rfl|n
      · exact ⟨_,List.mem_cons_self,h⟩
      obtain ⟨_,hit,k⟩ := ih n
      exact ⟨_,.tail _ hit,k⟩
  obtain ⟨v,mv,corr⟩ := get rows plain
  obtain ⟨r,mr,hit⟩ := List.mem_flatMap.mp mv
  obtain ⟨l,h⟩ := cell_range r.cells hit
  have ref := m.shape.bounds (!d)
  rw [Bool.not_not] at ref
  obtain ⟨lo,hi⟩ := ref z plain v.lo v.hi corr.low corr.high
  have pair := (m.strip d).some
  have low := (below_of_band pair.strip.toGeometry (l:=r.a.point.1) (h:=r.b.point.1)
    (eq ▸ List.mem_map_of_mem (f:=Seeding.columns) mr)).2
  rw [lo,hi]
  exact fun _ p => low _ ⟨l.trans_lt p.1,p.2.trans_le h⟩

end Cross

end DCH.Unified.Merger.SpineCore.Init
