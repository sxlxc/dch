module

public import DCH.Incremental.EdgeTestMachine
import Mathlib.Tactic

/-! Vertical searches compare the query ratio with the incoming edge.
Equality with an expiry fails the test, selecting the line active to
its right. A first vertex always passes a finite probe. -/
@[expose] public section
noncomputable section
namespace DCH.Incremental.NeighborPayload
open PointerMachine Merger Merger.Physical.BridgeCode RBTree RBNode Columns.TreeMachine BoundaryMachine
open FingerTree.ReadCode.Block (Heap)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open scoped Classical

def ratioProducts : Code := ops [
  .assignment (.arithmetic .sub 4 6 8),.assignment (.arithmetic .mul 12 8 10),
  .assignment (.arithmetic .sub 5 7 9),.assignment (.arithmetic .mul 13 9 11)]

def timeCompare : Code := .seq ratioProducts (decideLess 10 11 true)
def timeTest : Code := .seq (fetch true)
  (.branch (.equal 6 15) (result true) (.seq fetchAdjacent timeCompare))

theorem timeCompare_exec (s : Mem) (p q : Point) (t : Ratio) (ord : q.1<p.1)
    (px : s.reg 4=.scalar p.1) (py : s.reg 5=.scalar p.2) (qx : s.reg 6=.scalar q.1)
    (qy : s.reg 7=.scalar q.2) (num : s.reg 12=.scalar t.num) (den : s.reg 13=.scalar t.den) :
    ∃ u,timeCompare.exec s=some u ∧ u.reg 2=flag (decide (t.value<edgeSlope q p)) := by
  simp only [Ratio.value,edgeSlope,div_lt_div_iff₀ t.positive (sub_pos.mpr ord)]
  simp [timeCompare,ratioProducts,ops,decideLess,result,flag,Merger.Physical.BridgeCode.set,assign,
    Script.exec,Atom.exec,Arithmetic.eval,Assignment.eval,Comparison.target,px,py,qx,qy,num,den,Store.put]
  split <;> simp_all [mul_comm]

theorem time_test (h : Heap 4) (env : Fin 16 → Word) (t : Ratio) (read : Word → Neighbors)
    (nil_ : env 15=.nil) (num : env 12=.scalar t.num) (den : env 13=.scalar t.den) :
    Test timeTest h env (situated h read) (fun w => decide ((t.value : WithTop ℝ)<expiry (read w))) := by
  apply makeTest (by simp [timeTest,timeCompare,ratioProducts,fetch,fetchAdjacent,ops,decideLess,result,adjacentHandle,
    ReadTest,ReadAtom,Merger.Physical.BridgeCode.set,assign,Scratch])
  intro s w heap args word rep
  obtain ⟨⟨a,l,r,ptr,rd,lp,_⟩,S,valid⟩ := rep
  let N := read w
  let z := fetched s N.point l
  have init := fetch_exec s (word.trans ptr) (heap ▸ rd) true
  have zero : z.reg 15=.nil := (args 15 (by decide)).trans nil_
  have lnk : z.reg 6=l := rfl
  rw [timeTest,Script.exec,init,Option.bind_some]
  change ∃ u : Mem,(Script.branch _ _ _ : Code).exec z=some u ∧ u.reg 2=flag (decide ((t.value : WithTop ℝ)<expiry N))
  cases e : N.prev with
  | none =>
    change AtOption h l N.prev at lp
    rw [e] at lp
    have missing := lnk.trans lp
    refine ⟨z.put 2 (flag true),by simp [Script.exec,Comparison.target,missing,zero,result_exec],?_⟩
    simp [expiry,e,Store.put]
  | some q =>
    change AtOption h l N.prev at lp
    rw [e] at lp
    have live : z.reg 6≠.nil := by obtain ⟨i,_,addr,_,_,_⟩ := lp;rw [lnk,addr];simp
    let m := adjacent z q
    have load_ : fetchAdjacent.exec z=some m := fetchAdjacent_exec z lnk (heap ▸ lp)
    have ord := valid.prev_ok
    change (match N.prev with | some x => Adjacent _ x N.point | none => _) at ord
    rw [e] at ord
    obtain ⟨u,ev,bit⟩ := timeCompare_exec m N.point q t ord.2.2.1 rfl rfl rfl rfl
      ((args 12 (by decide)).trans num) ((args 13 (by decide)).trans den)
    exact ⟨u,by simp [Script.exec,Comparison.target,live,zero,load_,ev],by simpa [expiry,e] using bit⟩

end DCH.Incremental.NeighborPayload
