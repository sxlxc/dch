module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Descend
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def compareFirst : Step R 10 :=
  Step.seqList [.read rRoot item0Field reg10,.read reg10 lowField reg11,.read rItem lowField reg12]

variable {d h : ℕ} {l r : Wing} {m : Item} {a f : Rows} {g : Reg}

theorem item_in_tree {v : NTree h} (ns : v.NodesStored a v.rootAddr)
    (nd : v.allAddrs.Nodup) (hm : m ∈ v.inOrder) : ∃ p, ItemStored a p m := by
  obtain ⟨xs,ys,ord⟩ := List.append_of_mem hm
  obtain ⟨_,e,st,_⟩ := locate_host ord nd ns
  exact ⟨_,st⟩

theorem item_in_wing {w : Wing} {side : Bool} (ns : (w.band d side).stored a)
    (nd : (w.band d side).keys.Nodup) (hm : m ∈ w.items side) : ∃ p, ItemStored a p m := by
  cases w with
  | empty => contradiction
  | full t x =>
    cases side
    · simp [Wing.items,atEnd] at hm
      rcases hm with hx|rfl
      · exact item_in_tree ns.1.1 (List.nodup_append.mp nd).1 hx
      · exact ns.2
    · simp [Wing.items,atEnd] at hm
      rcases hm with rfl|hx
      · exact ns.1
      · exact item_in_tree ns.2.1 (List.nodup_append.mp nd).2.1 hx

theorem Scene.item {v : NTree h} (sc : Scene d l v r m a) : ∃ p, ItemStored a p m := by
  have st := sc.live.stored
  have nd := List.nodup_append.mp sc.live.nd
  have nd' := List.nodup_append.mp nd.1
  rcases List.mem_append.mp sc.pivot with h|h
  · rcases List.mem_append.mp h with hl|hv
    · exact item_in_wing (w := l) (side := false) (d := d) st.1.1 nd'.1 hl
    · exact item_in_tree st.1.2.1 nd'.2.1 hv
  · exact item_in_wing (w := r) (side := true) (d := d) st.2 nd.2.1 h

theorem compareFirst_exec {v : NTree (d+1)} (sc : Scene d l v r m a) (io : Cursor l v r m g) :
    ∃ u side, compareFirst.exec ⟨g,a ∪ f⟩ = some ⟨u,a ∪ f⟩ ∧ Cursor l v r m u ∧
      Selects v m side ∧ (Comparison.less reg11 reg12).target (⟨u,a ∪ f⟩ : Store24) = some (!side) := by
  obtain ⟨⟨row,hl,_,_,_,_,_,i0,_⟩,its,_⟩ := sc.live.stored.1.2.1
  obtain ⟨x,xs,hx⟩ := List.exists_cons_of_ne_nil (List.length_pos_iff.mp v.hlo)
  obtain ⟨rx,lx,_,_,_,_,_,kx,_⟩ := its x (by simp [hx])
  obtain ⟨_,rm,lm,_,_,_,_,_,km,_⟩ := sc.item
  have ix : row item0Field = .ptr x.addr := by simp [i0,hx,optPtr]
  let u := Function.update g reg10 (row item0Field)
  let w := Function.update u reg11 (rx lowField)
  let y := Function.update w reg12 (rm lowField)
  have ex : compareFirst.exec ⟨g,a ∪ f⟩ = some ⟨y,a ∪ f⟩ :=
    Step.exec_seq (Step.exec_read _ _ _ (s := ⟨g,a ∪ f⟩) io.root (lookup_union_owned hl))
      (Step.exec_seq (Step.exec_read reg10 _ _ (s := ⟨u,a ∪ f⟩) ix (lookup_union_owned lx))
        (Step.exec_read rItem _ _ (s := ⟨w,a ∪ f⟩) io.pivot (lookup_union_owned lm)))
  refine ⟨y,!(decide (x.key < m.key)),ex,⟨io.root,io.pivot,io.left,io.lkey,
    io.right,io.rkey,io.nil⟩,⟨x,by rw [hx]; rfl,by simp⟩,?_⟩
  have eq : y reg11 = .scalar x.key := kx
  have em : y reg12 = .scalar m.key := km
  simp [Comparison.target,eq,em]
