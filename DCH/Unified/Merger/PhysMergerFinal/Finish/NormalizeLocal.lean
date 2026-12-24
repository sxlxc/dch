module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeSingle
import Mathlib.Tactic

/-! A local packet condition admits constant-time normalization of joins with two live outer trees. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace Normal
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Split)
open FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem Row
open FingerTree24SplitJoin (Rep)
open SplitterFast DisjointCoreCreate
open Splitter.Full (Side protect overlay protect_runs flip_runs)
open scoped Classical
open DisjointCoreTwoPhase (traversal)

variable {s t : Mem} {xs ys zs : List Item} {p q : ℕ} {a g b f h : Rows}
  {es : Entries} {c : ProtectedColoring es.length} {w : Word} {v : Regs}
  {back : Bool} {far credit : ℕ}
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

def CleanPacket (h : Heap) (ys : List Item) : Prop :=
  ∀ it ∈ ys, ∀ r, h.lookup it.addr = some r →
    ∀ j i, r j = .ptr i → j = nextField ∨ j = payloadField

theorem packet_keys (pk : Packet f ys g) :
    f.keys ⊆ g.keys ∧ Internal g (firstPtr ys) ∧ ∀ v ∈ ys, v.addr ∈ g := by
  induction pk with
  | nil => exact ⟨Finset.Subset.refl _,by simp [Internal,firstPtr,optPtr],by simp⟩
  | @cons v vs a r _ _ _ _ _ _ ih =>
    refine ⟨?_,?_,?_⟩
    · rw [keys_insert_eq]
      exact fun _ m => Finset.mem_insert_of_mem (ih.1 m)
    · intro i e
      obtain rfl := Word.ptr.inj e
      rw [keys_insert_eq];exact Finset.mem_insert_self ..
    intro w m
    rcases List.mem_cons.mp m with rfl|n
    · exact Finmap.mem_insert.mpr (.inl rfl)
    exact Finmap.mem_insert.mpr (.inr (ih.2.2 w n))

theorem packet_clean (pk : Packet f ys g) : CleanPacket g ys := by
  induction pk with
  | nil => simp [CleanPacket]
  | @cons v vs a r pkt fresh _ _ _ safe ih =>
    intro w m row lk
    rcases List.mem_cons.mp m with rfl|m
    · rw [Finmap.lookup_insert] at lk
      cases Option.some.inj lk
      exact safe
    have ne : w.addr ≠ v.addr := fun e =>
      fresh (e ▸ (packet_keys pkt).2.2 w m)
    rw [Finmap.lookup_insert_of_ne _ ne] at lk
    exact ih w m _ lk

theorem packet_reach (pk : Packet f ys g) (clean : CleanPacket g ys)
    (base : Payload.Targets f es) (sub : values ys ⊆ es) :
    Payload.Targets g es := by
  induction pk with
  | nil => exact base
  | @cons v vs a r pkt fresh key pay next _ ih =>
    have body : Payload.Targets a es := by
      apply ih _ (fun _ m => sub (List.mem_cons_of_mem _ m))
      intro w mw r' lk
      have ne : w.addr ≠ v.addr := fun e =>
        fresh (e ▸ (packet_keys pkt).2.2 w mw)
      exact clean w (.tail _ mw) r' ((Finmap.lookup_insert_of_ne _ ne).trans lk)
    intro i row rd j k ptr
    have inc : k ∈ a.keys → k ∈ (a.insert v.addr r).keys := by
      rw [keys_insert_eq];exact Finset.mem_insert_of_mem
    by_cases e : i = v.addr
    · subst i
      have top := clean v List.mem_cons_self _ rd _ _ ptr
      rw [Finmap.lookup_insert] at rd
      obtain rfl := Option.some.inj rd
      rcases top with rfl|rfl
      · exact .inl (inc ((packet_keys pkt).2.1 k (next.symm.trans ptr)))
      exact .inr ⟨v.key,sub (show (v.key,Word.ptr k) ∈ values (v::vs) from
        by rw [←pay.symm.trans ptr]; exact List.mem_cons_self)⟩
    rw [Finmap.lookup_insert_of_ne _ e] at rd
    exact (body i row rd j k ptr).imp inc id

theorem union_reach (sep : a.Disjoint b) (left : Payload.Targets a (values xs))
    (right : Payload.Targets b (values zs)) (ys : List Item) :
    Payload.Targets (a ∪ b) (values (xs ++ ys ++ zs)) := by
  intro i r rd j k eq
  have lift {q : Heap} {vs : List Item} (target : Payload.Targets q (values vs))
      (lk : q.lookup i = some r) (rows : q.keys ⊆ (a ∪ b).keys)
      (sub : vs ⊆ xs ++ ys ++ zs) :
      k ∈ (a ∪ b).keys ∨ ∃ x, (x,Word.ptr k) ∈ values (xs ++ ys ++ zs) :=
    (target i r lk j k eq).imp (fun m => rows m) (fun ⟨x,m⟩ =>
      ⟨_,List.map_subset _ sub m⟩)
  rcases Finmap.mem_union.mp (Finmap.mem_of_lookup_eq_some rd) with m|m
  · obtain ⟨row,lk⟩ := Finmap.mem_iff.mp m
    obtain rfl := Option.some.inj (rd.symm.trans (TieBookWrapper.leftRead lk))
    exact lift left lk (by rw [Finmap.keys_union];exact Finset.subset_union_left)
      (fun _ mv => List.mem_append_left _ (List.mem_append_left _ mv))
  obtain ⟨row,lk⟩ := Finmap.mem_iff.mp m
  obtain rfl := Option.some.inj (rd.symm.trans (TieBookWrapper.rightRead sep lk))
  exact lift right lk (by rw [Finmap.keys_union];exact Finset.subset_union_right)
    (List.subset_append_right ..)

theorem stored_join (shape : Layout v xs ys zs p q a b h)
    (clean : CleanPacket h ys) (one : v 6 = .nil) (two : v 10 = .nil) :
    Payload.LocalRow h (snap v true) ∧ Payload.Targets h (values (xs ++ ys ++ zs)) := by
  obtain ⟨inc,cur,_⟩ := packet_keys shape.pkt
  refine ⟨?_,packet_reach shape.pkt clean
    (union_reach shape.dis (open_targets shape.root) (open_targets shape.side.shape) ys)
    (List.map_subset _ (fun _ m => List.mem_append_left _ (List.mem_append_right _ m)))⟩
  rw [Finmap.keys_union] at inc
  intro i j e
  have l (m : j ∈ a.keys) := inc (Finset.mem_union_left _ m)
  have r (m : j ∈ b.keys) := inc (Finset.mem_union_right _ m)
  fin_cases i
  · exact l (root_key shape.root _ e)
  · exact l (ptr_key shape.root 1 _ ((ptr_first xs).trans (shape.left.symm.trans e)))
  · exact l (ptr_key shape.root xs.length _ ((ptr_last xs).trans (shape.right.symm.trans e)))
  · exact Word.noConfusion (one.symm.trans e)
  · exact r (root_key shape.side.shape _ e)
  · exact r (ptr_key shape.side.shape 1 _ ((ptr_first zs).trans (shape.side.left.symm.trans e)))
  · exact r (ptr_key shape.side.shape zs.length _
      ((ptr_last zs).trans (shape.side.right.symm.trans e)))
  · exact Word.noConfusion (two.symm.trans e)
  · exact cur j (shape.cur.symm.trans e)
  exact Word.noConfusion (show Word.scalar _ = Word.ptr _ from e)

end Normal
end DCH.Unified.Merger.PhysMergerFinal.Finish
