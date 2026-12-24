module
public import DCH.Unified.Merger.TwoPhaseEngine.SelectStarts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

open ColumnRay CertRefine SymbolicApply DisjointCoreCreate.Anchors
open DisjointCoreTwoPhase.Scan
namespace Wing

open FingerTree24Mut
variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f h g : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {cur : Word} {s : State}

/-- One ray and the strict interior columns billed to it. A prefixed
shortcut sample has constant cost and never appears in the bill. -/
def Route (x : Data) (sd : Bool) (τ : Params) (f : Heap) (c : PointCertificate S T G)
    (j : ColumnRay.Shot) (back : Bool) (cur : Word) (vs paid : List Loc) (out : Line) :=
  paid.Sublist (charged τ c x sd back j vs) ∧
    ∃ samples a b rt, DisjointCoreTwoPhase.Path f back j.stop cur samples ∧
      Landing x sd τ f c j back cur samples a b rt ∧ out = record j.line a b rt ∧
      (Direct.swept (rayLine j.line) samples).length ≤ paid.length + 4

variable {vs paid : List Loc} {out : Line}

theorem Route.run (route : Route x sd τ f c j back cur vs paid out)
    (p : Setup x sd τ f c j back) (pr : Present s.heap j back) (inc : Seed.Contains f s.heap)
    (aim : Exact.Target s j back cur) :
    ∃ t k, (Exact.fireAt back).Runs s t k s.size ∧ saved t = saved s ∧
      Changes (j.cells back) s.heap t.heap ∧ ColumnRay.Done x sd τ c j back t.heap ∧
      t.heap.lookup j.line.addr = some (lineRow out) ∧
      field t.heap j.site.addr (outer (!back)) = (if back then j.l else j.r) ∧
      k ≤ C_slice * (paid.length + 4) + 91 := by
  obtain ⟨_,_,_,_,_,path,land,rfl,bill⟩ := route
  obtain ⟨_,_,go,keep,modi,done_,ln,cur,price⟩ := firePinned_runs p pr inc aim path land
  exact ⟨_,_,go,keep,modi,done_,ln,cur,price.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ bill) _)⟩

def outerTip (back : Bool) (k : Cut) := if back then k.left else k.right

structure Covered (x : Data) (sd : Bool) (f : Heap) (j : ColumnRay.Shot)
    (back : Bool) (k : Cut) (i : ℕ) (tip : Loc) : Prop where
  mem : k ∈ x.cuts sd
  pins : SpineFront.SurvivingCutPins x f
  ne : Word.ptr i ≠ j.stop
  read : ∃ row, f.lookup i = some row ∧ row 7 = .ptr k.addr ∧
    row (DisjointCoreTwoPhase.link back) = .ptr tip.addr

variable {k : Cut} {i : ℕ} {tip : Loc} {ts : List TaggedPoint}

theorem Covered.extend (cover : Covered x sd f j back k i tip)
    (path : DisjointCoreTwoPhase.Path f back j.stop (.ptr tip.addr) ts) :
    DisjointCoreTwoPhase.Path f back j.stop (.ptr i) ((outerTip back k).point :: ts) := by
  obtain ⟨row,rd,own,nxt⟩ := cover.read
  obtain ⟨⟨dl,dr⟩,_,_,_,_,_,lk,l,r,_⟩ := cover.pins sd k cover.mem
  refine .step (a:=(outerTip back k).cache) cover.ne rd (.shortcut own lk ?_) ?_ (nxt ▸ path)
  · cases back
    · exact r
    exact l
  cases back
  · exact ⟨_,dr,rfl,rfl,rfl⟩
  exact ⟨_,dl,rfl,rfl,rfl⟩

theorem Covered.lands (cover : Covered x sd f j back k i tip)
    (path : DisjointCoreTwoPhase.Path f back j.stop (.ptr tip.addr) ts)
    (hit : Scan.side j.line (outerTip back k) = false)
    (br : Scan.Bracket τ back j.line k.left (some k.right) c ∨
      Scan.Contact τ (if back then c.left else c.right) k.left (some k.right) j.line) :
    Route x sd τ f c j back (.ptr i) vs [] (record j.line k.left (some k.right) (some k.addr)) := by
  obtain ⟨_,_,_,_,_,_,lk,l,r,_⟩ := cover.pins sd k cover.mem
  obtain ⟨_,rd,own,_⟩ := cover.read
  refine ⟨List.nil_sublist _,_,_,_,_,cover.extend path,⟨?_,?_,br⟩,rfl,?_⟩
  · unfold Scan.side at hit
    simp only [lastAt,exit,hit,Bool.false_eq_true,ite_false]
    exact .cut k rd own lk l r
  · simp only [Option.mem_def,Option.some.injEq,forall_eq']
    exact .inr ⟨_,cover.mem,rfl,rfl⟩
  · unfold Scan.side at hit
    simp [Direct.swept,hit]

theorem Covered.hit (cover : Covered x sd f j back k i tip)
    (path : DisjointCoreTwoPhase.Path f back j.stop (.ptr tip.addr) ts)
    (hit : Scan.side j.line (outerTip back k) = false)
    (br : Scan.Bracket τ back j.line k.left (some k.right) c) :
    Route x sd τ f c j back (.ptr i) vs [] (record j.line k.left (some k.right) (some k.addr)) :=
  cover.lands path hit (.inl br)

end Wing
end DCH.Unified.Merger.TwoPhaseEngine
