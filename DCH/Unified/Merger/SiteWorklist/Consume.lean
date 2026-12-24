module

public import DCH.Unified.Merger.SiteWorklist.Cross
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Inversion
open PerturbCmp SymbolicApply
open Splitter (OpenTreeRep)
open Splitter.ClosedTree (Run lifted liftCode moreLoop doneLoop)
open FingerTree24Mut (C_pot_del C_del)

def erase (b : Bool) := if b then Splitter.deleteMaxRoutine else Splitter.deleteMinRoutine

variable {s t : Splitter.Mem} {xs ys : List Item} {p : ℕ} {h f : Rows 10}
    {d : Strip} {b : Bool} {x : Item}

theorem erase_runs (tree : OpenTreeRep s xs p h f) (ord : order b xs = x::ys) :
    ∃ t zs q g w, (erase b).Runs s t w s.size ∧ OpenTreeRep t zs q g f ∧
      order b zs = ys ∧ t.reg 29 = .scalar x.key ∧ t.reg 30 = x.payload ∧
      w+C_pot_del*q ≤ C_pot_del*p+C_del+16 := by
  cases b
  · simp only [order,Bool.false_eq_true,ite_false] at ord
    subst xs
    obtain ⟨t,q,g,w,go,rep,key,pay,cost⟩ := Splitter.deleteMinRoutine_runs tree
    exact ⟨t,ys,q,g,w,go,rep,rfl,key,pay,cost⟩
  simp only [order,ite_true] at ord
  have e := congrArg List.reverse ord
  simp only [List.reverse_reverse,List.reverse_cons] at e
  subst xs
  obtain ⟨t,q,g,w,go,rep,key,pay,cost⟩ := Splitter.deleteMaxRoutine_runs tree
  rw [List.getLast?_append] at key pay
  exact ⟨t,ys.reverse,q,g,w,go,by simpa using rep,by simp [order],key,pay,cost⟩

def choose (b : Bool) := Splitter.ClosedTree.branch 2 27 skip (liftCode (erase b))
def inspectStrip (b : Bool) := Splitter.ClosedTree.seq (outer b) test
def body (b : Bool) := Splitter.ClosedTree.branch (finger b) 27
  (liftCode ((Step.clear 29).toRoutine 27)) (Splitter.ClosedTree.seq (inspectStrip b) (choose b))
def walk (b : Bool) := Splitter.ClosedTree.loop (body b)
def fee (d : Strip) := Ray.fee*d.paid + Color.clock + 24

theorem inspect_runs (tree : OpenTreeRep s xs p h f) (ord : order b xs = x::ys)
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

theorem consume_runs (tree : OpenTreeRep s xs p h f) (ord : order b xs = x::ys)
    (scan : Run (inspectStrip b) s t (fee d-5) s.size) (k : Checked s t x d)
    (inv : d.advance) :
    ∃ u zs q g w, Run (body b) s u w s.size ∧ u.size ≤ s.size ∧
      OpenTreeRep u zs q g f ∧ order b zs = ys ∧ u.reg 29 ≠ .nil ∧ u.reg 30 = x.payload ∧
      w+2+C_pot_del*q ≤ C_pot_del*p+fee d+C_del+20 := by
  have live : s.reg (finger b) ≠ s.reg 27 := by simp [(head tree ord).1,tree.null]
  have nt : t.reg 2 ≠ t.reg 27 := by rw [(k.tree tree).null];exact k.bit.mpr inv
  obtain ⟨u,zs,q,g,w,go,tr,eq,key,pay,cost⟩ := erase_runs (k.tree tree) ord
  have sz : t.size = s.size := congrArg (fun h : Rows 10 => h.keys.card) k.heap
  have bound := go.output_size
  have min : 5 ≤ fee d := by unfold fee;omega
  exact ⟨u,zs,q,g,_,(Run.no live (scan.seq (Run.no nt (lifted go)))).mono le_rfl
    (by omega),by omega,tr,eq,by simp [key],pay,by omega⟩

end Inversion

end DCH.Unified.Merger.SiteWorklist
