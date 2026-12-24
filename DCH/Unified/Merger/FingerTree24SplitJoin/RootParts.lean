module

public import DCH.Unified.Merger.FingerTree24SplitJoin.ReleaseOpen
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

theorem EdgeGap.exposed_parts {h H : ℕ} {side : Bool} (e : EdgeGap side h H)
    {a b f : Rows} (op : e.Exposed a b f) (dl : ∀ i > h, DLLAt a (e.tree.levelAt i)) :
    Band.Replaces (Band.tree h e.tree) (Band.triple h e.first e.sep e.second) a b := by
  have perm : e.tree.allAddrs.Perm (together e.first e.sep e.second) := by
    refine e.perm.trans ?_
    cases side
    · change List.Perm _ (e.piece.allAddrs ++ [e.sep.addr] ++ e.outer.allAddrs)
      rw [List.perm_iff_count]; intro x; simp only [List.count_append]; omega
    · exact List.Perm.refl _
  have outer (i) (hi : h < i) : DLLAt b (e.outer.levelAt i) := by
    have d := dl i hi
    rw [e.levels,e.piece.levelAt_gt hi] at d
    exact (show DLLAt a (e.outer.levelAt i) by simpa using d).congr fun x _ => op.keep x
  have pc (i) (hi : h < i) : DLLAt b (e.piece.levelAt i) := by
    rw [e.piece.levelAt_gt hi]; intro k hk; simp at hk
  refine ⟨op.keys.trans ?_,perm.nodup_iff.mp op.nd,?_,e.inorder.symm,?_,
    fun _ _ => op.keep _,fun _ _ _ _ => op.keep _⟩
  · ext i; simp only [List.mem_toFinset]; exact perm.mem_iff
  · cases side
    · exact ⟨⟨⟨op.branch,pc⟩,_,op.item⟩,op.rem,outer⟩
    · exact ⟨⟨⟨op.rem,outer⟩,_,op.item⟩,op.branch,pc⟩
  · intro i _
    simp only [Band.triple,Band.level_append,Band.single,Band.tree,List.append_nil,e.levels]
    cases side <;> rfl

def slots : {h : ℕ} → NTree h → ℕ
  | 0, t => t.items.length
  | _+1, t => t.items.length

/-- Peeling one child leaves either the compacted root or its sole
remaining child. In the latter case the old root is released. -/
structure RootParts (side : Bool) {h : ℕ} (v : NTree (h+1)) where
  height : ℕ
  rest : NTree height
  piece : NTree h
  sep : Item
  order : v.inOrder = if side then sequenceOf rest sep piece else sequenceOf piece sep rest
  shape : height = h ∨ (height = h+1 ∧ slots rest < v.items.length)
  credit : rest.credit + piece.credit ≤ v.credit + 2
  slot : (if side then v.items.getLast? else v.items.head?) = some sep

namespace RootParts
variable {side : Bool} {h : ℕ} {v : NTree (h+1)} (e : RootParts side v)

def band := if side then Band.triple h e.rest e.sep e.piece else Band.triple h e.piece e.sep e.rest

def leftAddr := if side then e.rest.rootAddr else e.piece.rootAddr
def rightAddr := if side then e.piece.rootAddr else e.rest.rootAddr

theorem len : e.band.items = v.inOrder := by
  rw [e.order]; cases side <;> rfl

theorem weight : e.band.weight ≤ v.credit + 2 := by
  have := e.credit
  cases side <;> simp [band,Band.triple,Band.tree,Band.single] <;> omega

end RootParts
