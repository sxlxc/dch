module
public import DCH.Unified.Merger.SpineCore.CrossPlace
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

abbrev End (τ : Params) (A : Inputs) (x : Data) (d : Bool) :=
  SiteEnd (Stu A d) (Stu A (!d)) (x.family τ (!d))

theorem Model.endpoint (m : Model τ A I x c) (mz : z ∈ spine x) (pol : z.polarity = d)
    (high : Bool) : ∃ e : End τ A x d, (Pin.edge high z).matches τ high e ∧
      Pin.column c high z = e.point.1 := by
  have plain := m.plain mz pol
  obtain ⟨a,b,l,u⟩ := Pin.matches_of_mem m.cert m.pad.legal plain
  have ref := m.shape.bounds (!d)
  rw [Bool.not_not] at ref
  obtain ⟨lo,hi⟩ := ref _ plain a b l u
  cases high
  · exact ⟨a,l,lo⟩
  exact ⟨b,u,hi⟩

theorem Model.equal (m : Model τ A I x c) {high : Bool} (mz : z ∈ spine x)
    (pol : z.polarity = d) (w : EdgeEquality (Stu A d) (Stu A (!d)) ∅)
    (col : Pin.column c high z = w.point.1) : (Pin.edge high z).kind = .equality := by
  obtain ⟨a,h,v⟩ := m.endpoint mz pol high
  let e := Seeding.install w (m.strip d).some.strip.front
  have same : a = .equality e := SiteEnd.column_injective (v.symm.trans col)
  subst a
  exact h.1

theorem Model.edges (m : Model τ A I x c) {high : Bool} (mz : z ∈ spine x)
    (pol : z.polarity = d) (kind : (Pin.edge high z).kind = .equality) :
    ∃ (e : EdgeEquality (Stu A d) (Stu A (!d)) ∅)
      (i : EdgeEquality (Stu A (!d)) (Stu A d) ∅) (l : Line),
      (Pin.edge high z).line = some l ∧ Pin.column c high z = e.point.1 ∧
      i.point = e.point ∧ l.a.eval τ = i.l ∧ l.b.eval τ = i.r := by
  obtain ⟨a,h,col⟩ := m.endpoint mz pol high
  cases a with
  | selected => exact Kind.noConfusion (kind.symm.trans h.1)
  | equality e =>
    obtain ⟨_,_,l,ml,ab,on_⟩ := h
    let p := (m.strip d).some
    obtain ⟨i,eq⟩ := p.strip.toGeometry.cross p.strip.lo p.strip.hi e (p.range e)
    have span := Exterior.segment_column ab.2.2.1.le on_
    rw [←eq] at span
    exact ⟨uncut e p.strip.front,uncut i p.strip.back,l,ml,col,eq,at_column ab (e:=i) span⟩

theorem Model.low (m : Model τ A I x c) (mz : z ∈ spine x) (pol : z.polarity = d)
    (kind : z.lo.kind = .equality) :
    ∃ (w : Joint A d) (l : Line), z.lo.line = some l ∧
      c.lo z = w.e.point.1 ∧ l.b.eval τ = w.i.r := by
  obtain ⟨e,i,l,ml,col,eq,_,b⟩ := m.edges (high:=false) mz pol kind
  change c.lo z = _ at col
  have low := m.band mz pol
  have lt := m.shape.order.width z mz
  rw [col] at low lt
  exact ⟨⟨e,i,eq,at_start eq lt low⟩,l,ml,col,b⟩

theorem Model.high (m : Model τ A I x c) (mz : z ∈ spine x) (pol : z.polarity = !d)
    (kind : z.hi.kind = .equality) :
    ∃ (w : Joint A d) (l : Line), z.hi.line = some l ∧
      c.hi z = w.e.point.1 ∧ l.a.eval τ = w.e.l := by
  obtain ⟨e,i,l,ml,col,eq,a,_⟩ := m.edges (high:=true) mz pol kind
  change c.hi z = _ at col
  have low := m.band mz pol
  have lt := m.shape.order.width z mz
  rw [col,←eq] at low lt
  cases d <;> exact ⟨⟨i,e,eq.symm,at_end eq.symm lt low⟩,l,ml,
    col.trans (congrArg Prod.fst eq.symm),a⟩

end Cross

end DCH.Unified.Merger.SpineCore.Init
