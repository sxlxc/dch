module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseLinks
import Mathlib.Tactic

/-! The doubled list may be traversed in any removal order. Each
surviving record keeps its two original defining points and pins. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

variable {base : Heap}

structure Stable (base h : Heap) (root : ℕ) (d : Bool) (cs : List Cut) : Prop
    extends Links h root d cs where
  pins : ∀ c ∈ cs, ∀ l r, SpineFront.PinnedRow base c l r → SpineFront.PinnedRow h c l r

theorem Stable.transfer (a : Stable base h root d cs)
    (eq : ∀ i ∈ root :: cs.flatMap Cut.ids, g.lookup i = h.lookup i) :
    Stable base g root d cs := by
  refine ⟨a.toLinks.transfer (fun _ m => eq _ (((Cut.addr_sub _).cons_cons _).subset m)),?_⟩
  intro u mu l r p
  obtain ⟨⟨pl,pr⟩,_,lk,rest⟩ := a.pins _ mu _ _ p
  have same (i) (m : i ∈ u.ids) := eq i (.tail _ (List.mem_flatMap.mpr ⟨_,mu,m⟩))
  exact ⟨⟨(same _ (by simp [Cut.ids])).trans pl,(same _ (by simp [Cut.ids])).trans pr⟩,
    _,(same _ List.mem_cons_self).trans lk,rest⟩

theorem Stable.deep (a : Stable base h root d cs) (off : v.addr ∉ root :: cs.flatMap Cut.ids) :
    Stable base (Fuse.deep h v) root d cs :=
  a.transfer (fun _ m => updField_lookup_ne _ _ (fun e => off ((Option.some.inj e).symm ▸ m)))

theorem Stable.tint (a : Stable base h root d cs) (off : v.addr ∉ root :: cs.flatMap Cut.ids) :
    Stable base (Fuse.tint h v r) root d cs := by
  unfold Fuse.tint
  split
  · exact a
  exact a.deep off

theorem private_copy (nd : (cs.flatMap Cut.ids).Nodup) (m : u ∈ cs)
    (mi : i ∈ [u.left.cache,u.right.cache]) : i ∉ cs.map Cut.addr := by
  intro e
  obtain ⟨k,mk,eq⟩ := List.mem_map.mp e
  by_cases h : u = k
  · subst k
    exact (List.nodup_cons.mp ((List.nodup_flatMap.mp nd).1 _ m)).1 (eq ▸ mi)
  have pw : cs.Pairwise (fun a b : Cut => a ≠ b → List.Disjoint a.ids b.ids) :=
    (List.nodup_flatMap.mp nd).2.imp (fun {a b} sep (_ : a ≠ b) => sep)
  let sym : Std.Symm (fun a b : Cut => a ≠ b → List.Disjoint a.ids b.ids) :=
    ⟨fun _ _ sep ne => (sep ne.symm).symm⟩
  exact List.disjoint_left.mp (pw.forall_of_forall (fun _ _ ne => (ne rfl).elim) m mk h)
    (List.mem_cons_of_mem _ mi) (eq ▸ List.mem_cons_self)

theorem relink_copy (n : i ∉ root :: (left ++ c::right).map Cut.addr) :
    (CutList.relink h root d (left.map Cut.addr).getLast? (right.map Cut.addr).head?).lookup i =
      h.lookup i := by
  simp only [List.mem_cons,List.map_append,List.map_cons,List.mem_append,not_or] at n
  have p : (left.map Cut.addr).getLast? ≠ some i := fun e => n.2.1 (List.mem_of_getLast? e)
  have q : (right.map Cut.addr).head? ≠ some i := fun e => n.2.2.2 (List.mem_of_head? e)
  rw [CutList.relink,updField_lookup_ne _ _ q]
  unfold bypassCut
  split
  · exact updField_lookup_ne _ _ (mt Option.some.inj (Ne.symm n.1))
  next j e => exact updField_lookup_ne _ _ (fun eq => p (e.trans eq))

theorem relink_keeps (lk : h.lookup i = some row) (ne : root ≠ i) (p q : Option ℕ) (d : Bool) :
    ∃ z, (CutList.relink h root d p q).lookup i = some z ∧
      ∀ k : Fin 10, k ≠ 2 → k ≠ 7 → z k = row k := by
  have first : ∃ z, (bypassCut h root d p q).lookup i = some z ∧
      ∀ k : Fin 10, k ≠ 2 → z k = row k := by
    cases p with
    | none => exact ⟨_,(updField_lookup_ne _ _ (mt Option.some.inj ne)).trans lk,fun _ _ => rfl⟩
    | some j =>
      obtain ⟨_,rd,fields⟩ := SpineFront.read_update lk (some j) 2 (optPtr q)
      exact ⟨_,rd,fun _ n => by simp [fields,n]⟩
  obtain ⟨_,rd,a⟩ := first
  obtain ⟨_,out,b⟩ := SpineFront.read_update rd q 7 (optPtr p)
  exact ⟨_,out,fun k n m => by rw [b,ite_eq_right (by simp [m]),a k n]⟩

theorem Stable.drop (a : Stable base h root d (left ++ c::right)) :
    Stable base (CutList.drop h root d left c right) root d (left ++ right) := by
  refine ⟨a.toLinks.erase,?_⟩
  intro u mu l r p
  have old : u ∈ left ++ c::right := by simp at mu ⊢;tauto
  obtain ⟨⟨lp,rp⟩,_,lk,k0,k1,k8,k9⟩ := a.pins u old _ _ p
  obtain ⟨nr,nd⟩ := List.nodup_cons.mp a.distinct
  have outside (i) (m : i ∈ u.ids) : root ≠ i :=
    fun e => nr (e.symm ▸ List.mem_flatMap.mpr ⟨_,old,m⟩)
  have off (i) (m : i ∈ u.ids) : i ∉ c.ids :=
    a.toLinks.split.2.2 i (.tail _ (List.mem_flatMap.mpr ⟨_,mu,m⟩))
  have copy (i) (m : i ∈ [u.left.cache,u.right.cache]) :
      (CutList.drop h root d left c right).lookup i = h.lookup i :=
    (after_drop (off i (.tail _ m))).trans (relink_copy (c:=c)
      (fun e => (private_copy nd old m) ((List.mem_cons.mp e).resolve_left
        (Ne.symm (outside i (.tail _ m))))))
  obtain ⟨_,rd,keep⟩ := relink_keeps lk (outside _ List.mem_cons_self)
    (left.map Cut.addr).getLast? (right.map Cut.addr).head? d
  exact ⟨⟨(copy _ (by simp)).trans lp,(copy _ (by simp)).trans rp⟩,
    _,(after_drop (off _ List.mem_cons_self)).trans rd,
    (keep 0 (by decide) (by decide)).trans k0,(keep 1 (by decide) (by decide)).trans k1,
    (keep 8 (by decide) (by decide)).trans k8,(keep 9 (by decide) (by decide)).trans k9⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
