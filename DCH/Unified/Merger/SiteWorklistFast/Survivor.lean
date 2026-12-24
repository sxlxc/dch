module
public import DCH.Unified.Merger.SiteWorklistFast.Commit
public import DCH.Unified.Merger.SiteWorklistFast.Stack
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklistFast
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open CertRefine hiding Row
open SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (firstPtr lastPtr values)
open SplitterFast (fastSplitter)
open SiteWorklist (Site SiteRow Kind Row State Code Micro Loaded pop push Regs Memory Machine bank
  view embed low seq branch embed_runs port_eq saved call_runs oracle cost load load_runs Ready
  weight mass reserve Context Projection Projected project projectCost project_runs Wires write
  putRow write_exec wiresR wiresL wiresOut forkStep paused fork_exec publish_exec eligible init
  archived archiveWires finish Atlas units mass_append reserve_append vertical)
open scoped Classical
open SiteWorklist.Inversion (root first last Tree dispose dispose_runs)
namespace Inversion

def survivor (x : Site) (s : State) (b : Bool) (q : ℕ) : Site :=
    let row := { x.cell with
      closed := false
      splitterHandle := s.reg (Fin.castAdd 16 (root b))
      first := s.reg (Fin.castAdd 16 (first b))
      last := s.reg (Fin.castAdd 16 (last b)) }
    { x with cell := row, phi := fastSplitter.openPhi x.inner q }

def saveWires (b : Bool) : Wires :=
  ![32,35,36,37,38,39,33,Fin.castAdd 16 (root b),Fin.castAdd 16 (first b),Fin.castAdd 16 (last b)]
def retain (b : Bool) : Code :=
  .seq 33 ((dispose (!b)).bank 16) ((write (saveWires b)).toRoutine 33)

variable {s : State} {x : Site} {g f a r : Rows 10} {xs ys : List Site}
    {b : Bool} {p q : ℕ} {drop : Entries}

theorem retain_runs (ctx : Context s x.cell) (out : FastWorklistRep g (s.reg 34) ys f)
    {tail : Rows 10} (rest : FastWorklistRep f x.cell.nextSite xs tail)
    (small : Tree (low s) (!b) drop p a) (len : drop.length ≤ 1)
    (live : Tree (low s) b x.inner q r) (heap : s.heap = a ∪ (r ∪ tail))
    (sep : a.Disjoint (r ∪ tail)) (d : r.Disjoint tail) :
    ∃ t u, (retain b).Runs s t 79 (s.size+1) ∧
      Stacks g t (survivor x u b q::xs) ys := by
  obtain ⟨y,go,hy,tr⟩ := dispose_runs (s:=low s) small len (ys:=x.inner) (g:=r)
    (q:=q) (by simpa using live) heap sep
  rw [Bool.not_not] at tr
  let u := y.extend (s.extra (R:=32) (K:=16))
  have start : ((dispose (!b)).bank 16).Runs s u 55 s.size := by
    have run := Routine.bank_runs _ (s.extra (R:=32) (K:=16)) go
    unfold low at run
    rwa [Store.extend_base] at run
  let site := survivor x u b q
  let t := putRow u (saveWires b) site.cell.row
  have ct : Context u x.cell := ⟨ctx.next,ctx.nil,ctx.left,ctx.right,ctx.head,ctx.tail,ctx.polarity⟩
  have ev : (write (saveWires b)).exec u = some t := by
    apply write_exec (by cases b <;> decide)
    intro j
    fin_cases j <;> simp [site,survivor,saveWires,SiteRow.row,ct.next,ct.left,ct.right,
      ct.head,ct.tail,ct.polarity,ct.nil,Splitter.bitWord]
  have run : ((write (saveWires b)).toRoutine 33).Runs u t 23 (u.size+1) :=
    (Step.sound _ _ ev).1
  have owned : Owns site r := by
    have eq : low u = y := Store.base_extend ..
    rw [←eq] at tr
    exact ⟨q,tr,rfl⟩
  have uh : u.heap = r ∪ tail := hy
  have fresh := FingerTree24Mut.fresh_notMem_heap u.heap
  have size := start.output_size
  refine ⟨t,u,(Routine.seq_runs 33 start run).mono le_rfl (by omega),
    by simp +decide [t,putRow,saveWires,Store.put,ct.nil],f,?_,?_⟩
  · simpa +decide [t,putRow,saveWires,Store.put] using (show FastWorklistRep g (u.reg 34) ys f from out)
  change FastWorklistRep f (.ptr (u.heap.keys.sup Nat.succ)) _ (u.heap.insert _ site.cell.row)
  rw [uh] at fresh ⊢
  exact .cons owned rest d fresh

end Inversion

end DCH.Unified.Merger.SiteWorklistFast
