module
public import DCH.Unified.Merger.DisjointCoreWindow.PatchRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

open IncidentLane
open TieBookWrapper (Mem)

variable {h g k f : Heap} {p : Word} {ys : List (Loc × IncidentRec)}
  {s t : Mem} {b : Bool} {xs : List Point} {D : Directory}

theorem book_keep (bk : Book h g p ys) {i : ℕ} {r : Row} (lk : h.lookup i = some r) :
    ∃ q, g.lookup i = some q ∧ ∀ j, j ≠ 6 → q j = r j := by
  induction bk with
  | nil => exact ⟨_,lk,fun _ _ => rfl⟩
  | @cons g v r' u xs prev rd vacant fresh ih =>
    obtain ⟨q,get,eq⟩ := ih
    have ne : i ≠ u.addr := fun e => fresh (e ▸ Finmap.mem_of_lookup_eq_some get)
    rw [install,Finmap.lookup_insert_of_ne _ ne]
    by_cases e : i = v.addr
    · subst i
      obtain rfl := Option.some.inj (get.symm.trans rd)
      exact ⟨_,Finmap.lookup_insert _,fun j n => (Function.update_of_ne n ..).trans (eq j n)⟩
    exact ⟨_,(Finmap.lookup_insert_of_ne _ e).trans get,eq⟩

theorem book_split (bk : Book h g p ys) (sp : Split h k f)
    (away : ∀ z ∈ ys, z.1.addr ∉ f) :
    ∃ w, Split g w f ∧ k.keys ⊆ w.keys := by
  induction bk with
  | nil => exact ⟨_,sp,Finset.Subset.refl _⟩
  | @cons g v r u xs prev rd vacant fresh ih =>
    obtain ⟨w,spl,sub⟩ := ih fun z m => away z (.tail _ m)
    refine ⟨_,(spl.insert (away _ List.mem_cons_self) _).insert (spl.fresh fresh).2 _,?_⟩
    rw [keys_insert_eq,keys_insert_eq]
    exact sub.trans ((Finset.subset_insert ..).trans (Finset.subset_insert ..))

theorem book_head (bk : Book h g p ys) :
    p = front ((ys.map Prod.fst).map Loc.addr) := by cases bk <;> rfl

theorem IndexedPatch.frame (idx : IndexedPatch s t b xs f)
    (rows : PatchRows D b false xs f s) :
    ∃ w, Split t.heap w f ∧ w.keys.card = 4 * xs.length ∧
      (∀ j ∈ s.heap.keys, j ∉ f → j ∈ w) := by
  obtain ⟨vs,ads,ys,pts,ok,bk,eq⟩ := idx.rows
  obtain ⟨k,sp,len⟩ := rows.frame
  have sub (z) (m : z ∈ ys) : z.1 ∈ vs := by
    apply List.mem_reverse.mp
    rw [← eq];exact List.mem_map_of_mem m
  obtain ⟨w,frame,more⟩ := book_split bk sp (fun z m => ok.locOut _ (sub z m))
  have n : ys.length = xs.length := by
    simpa [packet] using congrArg List.length
      (show (ys.map Prod.fst).reverse.map Loc.point = packet false b xs by
        rw [eq,List.reverse_reverse,pts])
  have size := bk.size
  rw [frame.size,sp.size] at size
  refine ⟨w,frame,by omega,?_⟩
  intro j m out
  rw [sp.eq,Finmap.mem_keys,Finmap.mem_union] at m
  exact Finmap.mem_keys.mp (more (Finmap.mem_keys.mpr (m.resolve_right out)))

end DCH.Unified.Merger.DisjointCoreWindow
