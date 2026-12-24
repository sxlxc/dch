module
public import DCH.Unified.Merger.SpineFront.GuardProof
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

open Extract
variable {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b : Bool}
  {p : Point} {h f : Heap} {s : Machine} {D : Directory}

/-- The lane in the forecast is the target of the splice. At this point
the old locator and search rows are still present in the exterior. -/
theorem slabAndPinDeletion_runs (rep : SpineCoreRep D root I K u k h)
    (edit : PerturbedEdit I K b p [] J G false)
    (sp : Split s.heap h f) (ptr : s.reg 2 = .ptr (u p)) (top : s.reg 31 = .ptr root)
    (dir : DirStored10 D f (I.points ∪ ([] : List Point).toFinset))
    (pkt : Supplied D f (s.reg 1) false []) :
    ∃ t mid owned ext before x data a lo hi rows l r,
      slabAndPinDeletion.Runs s t (C_slab + 1 + 26) s.size ∧
      PostSlab root I J K G u b false p [] h f (low mid) owned before x a lo hi rows l r ∧
      Split t.heap owned (ext ∪ f) ∧ ext.Disjoint f ∧ ext.keys = before.keys ∧
      Saved (low t) h root l (ids rows) r ∧ t.reg 1 = front (ids rows) ∧
      Candidates (bank t) x lo a.pivot hi (s.reg 1) ∧ Forecast x data I J K G b false a lo hi [] [] ∧
      SurvivingCutPins data ext := by
  obtain ⟨mid,owned,before,x,a,lo,hi,rows,l,r,run,post,cand,_⟩ :=
    spineSlab_runs rep edit sp ptr top dir pkt
  obtain ⟨t,go,split,dis,save,head,kept⟩ := pinDeletion_runs post cand
  obtain ⟨data,out,_⟩ := post.forecast edit (vs:=[]) rfl ⟨fun _ => .nil,t.heap⟩
  exact ⟨_,mid,_,_,_,_,_,_,_,_,_,_,_,(Routine.seq_runs 19 run go).mono le_rfl
    (max_le le_rfl run.output_size),post,split,dis,retarget_keys,save,head,kept.symm ▸ cand,
    out,out.deleted_pins post edit⟩

/-- The deletion that rules out fixed lane endpoints supports
the repaired pins. The heap is produced by the machine on that input. -/
theorem five_pins :
    ∃ (D : Directory) (I J : Inputs) (p : Point) (root k : ℕ) (u : Name) (h f : Heap)
        (s : Machine),
      I.left = [] ∧ I.right.length = 5 ∧ SpineCoreRep D root I ∅ u k h ∧
      PerturbedEdit I ∅ true p [] J ∅ false ∧ Split s.heap h f ∧
      s.reg 2 = .ptr (u p) ∧ s.reg 31 = .ptr root ∧
      ∃ t owned ext x data a lo hi,
        slabAndPinDeletion.Runs s t (C_slab + 1 + 26) s.size ∧
        Split t.heap owned (ext ∪ f) ∧ ext.Disjoint f ∧ Layout x root I u h ∧ Tip x p ∧
        Forecast x data I J ∅ ∅ true false a lo hi [] [] ∧ SurvivingCutPins data ext ∧
        ∀ g, ¬ FixedCutEndpoints data g := by
  obtain ⟨D,I,J,p,root,k,u,h,f,v,_,_,_,_,nil,len,_,rep,_,edit,sp,ptr,top,dir,pkt,impossible⟩ :=
    reachable
  let s : Machine := v.extend (fun _ : Fin 16 => .nil)
  have read (i : Fin 124) : s.reg (Fin.castAdd 16 i) = v.reg i := by simp [s,Store.extend]
  have arg : s.reg 2 = .ptr (u p) := (read 2).trans ptr
  have hd : s.reg 31 = .ptr root := (read 31).trans top
  have input : Supplied D f (s.reg 1) false [] := by rw [show s.reg 1 = v.reg 1 from read 1];exact pkt
  refine ⟨D,I,J,p,root,k,u,h,f,s,nil,len,rep,edit,sp,arg,hd,?_⟩
  obtain ⟨t,_,owned,ext,_,x,data,a,lo,hi,_,_,_,run,post,split,dis,_,_,_,_,out,pins⟩ :=
    slabAndPinDeletion_runs rep edit sp arg hd dir input
  have layout : Layout x root I u h := ⟨post.full (.of_rep rep),post.logical,post.header⟩
  obtain ⟨tip,off⟩ := impossible x layout
  refine ⟨t,owned,ext,x,data,a,lo,hi,run,split,dis,layout,tip,out,pins,?_⟩
  intro g ends
  apply off data g
  refine ⟨out.src true,ends,?_⟩
  filter_upwards [out.exact] with τ facts
  exact fun k m act => ((facts true).1.exactFamily k).mpr ⟨m,act⟩

end DCH.Unified.Merger.SpineFront
