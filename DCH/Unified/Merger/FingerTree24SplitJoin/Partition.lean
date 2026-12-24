module

public import DCH.Unified.Merger.FingerTree24SplitJoin.DropChild
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

theorem restrict_rows {a b f : Rows} {xs : List ℕ} (eq : a = b ∪ f)
    (keys : b.keys = xs.toFinset) {i : ℕ} (hi : i ∈ xs) : b.lookup i = a.lookup i := by
  rw [eq]
  exact (Finmap.lookup_union_left (Finmap.mem_keys.mp (by rw [keys]; exact List.mem_toFinset.mpr hi))).symm

namespace BinaryEdge
variable {h H : ℕ} {side : Bool} {g : Reg} {a b c f : Rows} (e : BinaryEdge side h H)

theorem partition (o : e.Unary a f) (ld : e.Ready g)
    (nd : e.tree.allAddrs.Nodup) (sort : List.Pairwise (· < ·) (e.tree.inOrder.map Item.key)) :
    ∃ r p c : Rows, UnderInv e.ctx e.host e.child e.rem r ⟨g,a ∪ f⟩ (p ∪ (c ∪ f)) ∧
      p.Disjoint (c ∪ f) ∧ c.Disjoint f ∧ Tree24Model e.piece.rootAddr e.piece.inOrder e.piece.credit p ∧
      c.keys = {e.sep.addr} ∧ ItemStored c e.host e.sep := by
  have perm := e.perm
  rw [List.append_assoc] at perm
  have dup := perm.nodup_iff.mp nd
  have ke : a.keys = (e.remKeys ++ (e.piece.allAddrs ++ [e.sep.addr])).toFinset := by
    rw [o.keys]; ext i; simp only [List.mem_toFinset]; exact perm.mem_iff
  obtain ⟨r,v,eq,d,kr,kv⟩ := partition_rows dup ke
  obtain ⟨nr,nv,_⟩ := List.nodup_append.mp dup
  obtain ⟨p,c,eq',dc,kp,kc⟩ := partition_rows nv kv
  have df := o.disj
  rw [eq,eq'] at df
  have ds := (Finmap.disjoint_union_left ..).mp df
  have ds' := (Finmap.disjoint_union_left ..).mp ds.2
  have hr : ∀ i ∈ e.remKeys, r.lookup i = a.lookup i := fun _ hx => restrict_rows eq kr hx
  have hp : ∀ i ∈ e.piece.allAddrs, p.lookup i = a.lookup i := by
    intro i hi
    exact (restrict_rows eq' kp hi).trans
      (restrict_rows (eq.trans (Finmap.union_comm_of_disjoint d)) kv (List.mem_append_left _ hi))
  have hc : c.lookup e.sep.addr = a.lookup e.sep.addr :=
    (restrict_rows (eq'.trans (Finmap.union_comm_of_disjoint dc)) kc (by simp)).trans
      (restrict_rows (eq.trans (Finmap.union_comm_of_disjoint d)) kv (by simp))
  have order : List.Pairwise (· < ·) (e.rem.map Item.key) ∧
      List.Pairwise (· < ·) (e.piece.inOrder.map Item.key) := by
    rw [e.order,List.map_append,List.pairwise_append,List.map_append,List.pairwise_append] at sort
    cases side
    · exact ⟨sort.2.1,sort.1.1⟩
    · exact ⟨sort.1.1,sort.2.1⟩
  have rp := e.ctx.ctxAddrs_under_perm e.host e.child
  refine ⟨r,p,c,⟨?_,?_,ld.root,ld.null,ld.host,e.rem_ne,rfl,nr,order.1,kr,
    o.ctx.congr_ctxAddrs (fun i hi => agreeStruct_of_lookup_eq (hr _ (rp.mem_iff.mpr (List.mem_append_left _ hi)))),
    UnderFocus.NodesStored.congr o.under (fun i hi => agreeStruct_of_lookup_eq
      (hr _ (rp.mem_iff.mpr (List.mem_append_right _ hi)))),
    dllAt_of_lookup_eq_on o.ir (fun i hi => hr _ (List.mem_append_left _ hi)),?_⟩,
    (Finmap.disjoint_union_right ..).mpr ⟨dc,ds'.1⟩,ds'.2,
    ⟨h,e.piece,rfl,rfl,(List.nodup_append.mp nv).1,order.2,kp,
      o.piece.congr (fun i hi => agreeStruct_of_lookup_eq (hp _ hi)),
      dllAt_of_lookup_eq_on o.ip (fun i hi => hp _ (List.mem_append_left _ hi)),
      fun i hi => dllAt_of_lookup_eq_on (o.dp i hi) (fun _ hx => hp _ (List.mem_append_right _ (node_mem hx))),
      rfl⟩,by simpa using kc,o.item.congr (agreeStruct_of_lookup_eq hc)⟩
  · simp [eq,eq',Finmap.union_assoc]
  · rw [← Finmap.union_assoc,← eq']
    exact (Finmap.disjoint_union_right ..).mpr ⟨d,ds.1⟩
  · intro i hi
    refine dllAt_of_lookup_eq_on (o.dl i hi) fun x hx => hr _ (List.mem_append_right _ ?_)
    exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩,hx⟩

end BinaryEdge
