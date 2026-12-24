module
public import DCH.Unified.Merger.SpineFront.Counterexample
public import DCH.Unified.Merger.SpineFront.Run
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

/-- The frozen routed edit entails the two geometric premises of the obstruction. -/
theorem routed_survival {root : ℕ} {I J : Inputs} {p : Point} {u u' : Name} {f ext : Heap}
    {x data : Data} {a : Anchors} {lo hi : Loc} {zs : List SiteData} {s t : Store R_win 10}
    (route : CutList.RoutedEdit root I J ∅ ∅ true false p [] u u' f x data a lo hi zs s t)
    (ends : FixedCutEndpoints data ext) : Surviving x data J ext := by
  refine ⟨(route.paths true).1,ends,?_⟩
  filter_upwards [route.exact] with τ facts
  exact fun k m act => ((facts true).1.exactFamily k).mpr ⟨m,act⟩

/-- The implementation reaches a real, separated queue for this edit.
No possible subsequent heap can pin both endpoints of each surviving cut. -/
theorem obstruction_after_slab :
    ∃ (D : Directory) (I J : Inputs) (p : Point) (root k : ℕ) (u : Name)
        (h f : Heap) (s t : Machine) (owned ext : Heap) (x : Data) (a : Anchors) (lo hi : Loc)
        (rows : List (Bool × SiteData)) (l r : List ℕ),
      I.left = [] ∧ I.right.length = 5 ∧ SpineCoreRep D root I ∅ u k h ∧
      PerturbedEdit I ∅ true p [] J ∅ false ∧ Split s.heap h f ∧
      s.reg 2 = .ptr (u p) ∧ s.reg 31 = .ptr root ∧
      DirStored10 D f (I.points ∪ ([] : List Point).toFinset) ∧ Supplied D f (s.reg 1) false [] ∧
      spineSlabRoutine.Runs s t C_slab s.size ∧
      PostSlab root I J ∅ ∅ u true false p [] h f (low t) owned ext x a lo hi rows l r ∧
      Candidates (bank t) x lo a.pivot hi (s.reg 1) ∧ Tip x p ∧
      ∀ (data : Data) (next : Heap), (data.lane true).map Loc.point = source J ∅ true →
        (∀ᶠ τ in levels, CutList.Geometry τ (painted τ I ∅) (painted τ J ∅) x data true) →
        ¬ FixedCutEndpoints data next := by
  obtain ⟨D,I,J,p,root,k,u,h,f,v,_,_,_,_,nil,len,_,rep,_,edit,sp,ptr,top,dir,pkt,impossible⟩ :=
    reachable
  let s : Machine := v.extend (fun _ : Fin 16 => .nil)
  have read (i : Fin 124) : s.reg (Fin.castAdd 16 i) = v.reg i := by simp [s,Store.extend]
  have arg : s.reg 2 = .ptr (u p) := (read 2).trans ptr
  have hd : s.reg 31 = .ptr root := (read 31).trans top
  have input : Supplied D f (s.reg 1) false [] := by rw [show s.reg 1 = v.reg 1 from read 1];exact pkt
  obtain ⟨t,owned,ext,x,a,lo,hi,rows,l,r,run,post,cand,_⟩ :=
    spineSlab_runs rep edit sp arg hd dir input
  obtain ⟨tip,off⟩ := impossible x ⟨post.full (.of_rep rep),post.logical,post.header⟩
  refine ⟨D,I,J,p,root,k,u,h,f,s,t,owned,ext,x,a,lo,hi,rows,l,r,nil,len,rep,edit,sp,arg,hd,
    dir,input,run,post,cand,tip,?_⟩
  intro data next lane geo ends
  apply off data next
  refine ⟨lane,ends,?_⟩
  filter_upwards [geo] with τ cert
  exact fun k m act => (cert.exactFamily k).mpr ⟨m,act⟩

end DCH.Unified.Merger.SpineFront
