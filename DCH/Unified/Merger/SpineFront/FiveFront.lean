module
public import DCH.Unified.Merger.SpineFront.FrontRun
public import DCH.Unified.Merger.SpineFront.Counterexample
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

/-- The repaired pins hold on the physically spliced five-point example,
including release of the old locator, node, cache and incident record. -/
theorem five_front :
    ∃ (D : Directory) (I J : Inputs) (p : Point) (root k : ℕ) (u : Name) (h f : Heap)
        (s : FrontMem),
      I.left = [] ∧ I.right.length = 5 ∧ SpineCoreRep D root I ∅ u k h ∧
      PerturbedEdit I ∅ true p [] J ∅ false ∧ Split s.heap h f ∧
      s.reg (arg 2) = .ptr (u p) ∧ s.reg (arg 31) = .ptr root ∧
      ∃ t owned ext x data a lo hi rows l r u' vs,
      (spineFrontRoutine false).Runs s t (workFront false []) (C_spine * volume I + 4 + f.keys.card) ∧
      PostFront root I J ∅ ∅ u u' true false p [] h f s t owned ext x data a lo hi rows l r vs ∧
      SurvivingCutPins data ext ∧ Tip x p ∧ (∀ g, ¬ FixedCutEndpoints data g) := by
  obtain ⟨D,I,J,p,root,k,u,h,f,v,_,_,_,_,nil,len,_,rep,_,edit,sp,ptr,top,dir,pkt,impossible⟩ :=
    reachable
  let y : Machine := v.extend (fun _ : Fin 16 => .nil)
  let z : Full := y.extend (fun _ : Fin R_win => .nil)
  let s : FrontMem := z.extend (fun _ : Fin 124 => .nil)
  have read (i : Fin 124) : s.reg (arg (Fin.castAdd 16 i)) = v.reg i := by
    simp [s,z,y,arg,main,Store.extend]
  have start : s.reg (arg 2) = .ptr (u p) := (read 2).trans ptr
  have hd : s.reg (arg 31) = .ptr root := (read 31).trans top
  have input : Supplied D f (s.reg (arg 1)) false [] := by
    rw [show s.reg (arg 1) = v.reg 1 from read 1];exact pkt
  refine ⟨D,I,J,p,root,k,u,h,f,s,nil,len,rep,edit,sp,start,hd,?_⟩
  obtain ⟨t,owned,ext,x,data,a,lo,hi,rows,l,r,u',vs,run,post⟩ :=
    spineFront_runs rep edit (deletion_guards edit) sp start hd dir input
  obtain ⟨_,_,slab⟩ := post.slab
  obtain ⟨tip,off⟩ := impossible x ⟨slab.full (.of_rep rep),slab.logical,slab.header⟩
  refine ⟨t,owned,ext,x,data,a,lo,hi,rows,l,r,u',vs,run,post,post.pins,tip,?_⟩
  intro g ends
  apply off data g
  refine ⟨post.model.src true,ends,?_⟩
  filter_upwards [post.model.exact] with τ facts
  exact fun k m act => ((facts true).1.exactFamily k).mpr ⟨m,act⟩

end DCH.Unified.Merger.SpineFront
