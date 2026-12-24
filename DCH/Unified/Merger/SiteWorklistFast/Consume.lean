module
public import DCH.Unified.Merger.SiteWorklistFast.Outer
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
open SiteWorklist.Inversion (Strip field finger order Fixed front_eq Scanned prepare outer rest_chain
  Checked test test_runs skip witness)
namespace Inversion
open PerturbCmp SymbolicApply
open Splitter.ClosedTree (Run lifted liftCode moreLoop doneLoop)
open FingerTree24Mut (C_pot_del C_del)


def erase (b : Bool) := if b then fastSplitter.deleteMax else fastSplitter.deleteMin
def fund (xs : List Item) (p : ℕ) := fastSplitter.openPhi (values xs) p

variable {s t : Splitter.Mem} {xs ys : List Item} {p : ℕ} {h f : Rows 10}
    {d : Strip} {b : Bool} {x : Item}

theorem erase_runs (tree : SplitterFast.Ready s xs p h f) (ord : order b xs = x::ys) :
    ∃ t zs q g w, (erase b).Runs s t w s.size ∧ SplitterFast.Ready t zs q g f ∧
      order b zs = ys ∧ t.reg 29 = .scalar x.key ∧ t.reg 30 = x.payload ∧
      w+fund zs q ≤ fund xs p + (SplitterFast.C_mut+4) := by

  obtain ⟨init,_,nil,unit,_⟩ := SplitterFast.initializeOpen tree.rep
  have pre : SplitterFast.Ready (SplitterFast.initialized s) xs p h f :=
    ⟨tree.shape,tree.heap,tree.disj,tree.left,tree.right,nil,unit⟩
  have sz : (SplitterFast.initialized s).size = s.size := rfl
  have bound {w q} {zs : List Item} (fee : w+C_pot_del*q ≤ C_pot_del*p+C_del+16)
      (len : zs.length = xs.length-1) :
      3+1+w+fund zs q ≤ fund xs p + (SplitterFast.C_mut+4) := by
    have h := SplitterFast.pop_fee (n:=xs.length) fee
    simp only [fund,fastSplitter.openPhi_spec,SplitterFast.openPhi,values,List.length_map,len]
    omega
  cases b
  · simp only [order,Bool.false_eq_true,ite_false] at ord
    obtain ⟨t,q,g,w,go,rep,key,pay,cost⟩ := SplitterFast.popMin_runs pre
    have pay' := bound (zs:=ys) cost (by simp [ord])
    subst xs
    exact ⟨t,ys,q,g,_,(Routine.seq_runs 27 init go).mono le_rfl (by omega),rep,rfl,key,pay,pay'⟩
  simp only [order,ite_true] at ord
  have e := congrArg List.reverse ord
  simp only [List.reverse_reverse,List.reverse_cons] at e
  obtain ⟨t,q,g,w,go,rep,key,pay,cost⟩ := SplitterFast.popMax_runs pre
  have pay' := bound (zs:=ys.reverse) cost (by simp [e])
  subst xs
  rw [List.getLast?_append] at key pay
  exact ⟨t,ys.reverse,q,g,_,(Routine.seq_runs 27 init go).mono le_rfl (by omega),
    by simpa using rep,by simp [order],key,pay,pay'⟩

def choose (b : Bool) := Splitter.ClosedTree.branch 2 27 skip (liftCode (erase b))
def inspectStrip (b : Bool) := Splitter.ClosedTree.seq (outer b) test
def body (b : Bool) := Splitter.ClosedTree.branch (finger b) 27
  (liftCode ((Step.clear 29).toRoutine 27)) (Splitter.ClosedTree.seq (inspectStrip b) (choose b))
def walk (b : Bool) := Splitter.ClosedTree.loop (body b)
def fee (d : Strip) := SiteWorklist.Ray.fee*d.paid + Color.clock + 24

theorem inspect_runs (tree : SplitterFast.Ready s xs p h f) (ord : order b xs = x::ys)
    (stored : d.Stored f b x) (go : s.reg 29 ≠ .nil) :
    ∃ t, Run (inspectStrip b) s t (fee d-5) s.size ∧ Checked s t x d := by
  have store : d.Stored s.heap b x := stored.mono (by
    intro i r lk
    rw [tree.heap,Finmap.lookup_union_right (fun m => tree.disj i m
      (Finmap.mem_of_lookup_eq_some lk)),lk])
  obtain ⟨u,scan,a⟩ := outer_runs tree ord store go
  obtain ⟨t,run,k⟩ := test_runs a store
  have sz : u.size = s.size := congrArg (fun h : Rows 10 => h.keys.card) a.heap
  exact ⟨t,(scan.seq run).mono (by unfold fee;omega) (by omega),k⟩

theorem consume_runs (tree : SplitterFast.Ready s xs p h f) (ord : order b xs = x::ys)
    (scan : Run (inspectStrip b) s t (fee d-5) s.size) (k : Checked s t x d)
    (inv : d.advance) :
    ∃ u zs q g w, Run (body b) s u w s.size ∧ u.size ≤ s.size ∧
      SplitterFast.Ready u zs q g f ∧ order b zs = ys ∧ u.reg 29 ≠ .nil ∧ u.reg 30 = x.payload ∧
      w+2+fund zs q ≤ fund xs p+fee d+SplitterFast.C_mut+8 := by
  have live : s.reg (finger b) ≠ s.reg 27 := by simp [(head tree ord).1,tree.null]
  have nt : t.reg 2 ≠ t.reg 27 := by rw [(keepTree k.toFixed tree).null];exact k.bit.mpr inv
  obtain ⟨u,zs,q,g,w,go,tr,eq,key,pay,cost⟩ := erase_runs (keepTree k.toFixed tree) ord
  have sz : t.size = s.size := congrArg (fun h : Rows 10 => h.keys.card) k.heap
  have bound := go.output_size
  have min : 5 ≤ fee d := by unfold fee;omega
  exact ⟨u,zs,q,g,_,(Run.no live (scan.seq (Run.no nt (lifted go)))).mono le_rfl
    (by omega),by omega,tr,eq,by simp [key],pay,by omega⟩

end Inversion

end DCH.Unified.Merger.SiteWorklistFast
