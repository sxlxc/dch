module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Wing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def park : Step R 10 := Step.seqList [
  .copy rItem reg18,.copy rKey reg19,.copy rPay reg20,.copy reg4 reg21,.copy reg5 reg9]

def pack (side : Bool) : Step R 10 :=
  if side then Step.seqList [
    .copy rRoot reg5,.copy rKey rRoot,.copy reg5 rKey,.copy reg21 reg4,
    .copy reg9 reg6,.copy reg19 reg21,.copy reg18 rPay]
  else Step.seqList [.copy rRoot reg4,.copy reg19 rRoot,.copy reg20 reg6,
    .copy reg9 reg20,.copy reg18 rPay]

def unpack (side : Bool) : Step R 10 :=
  if side then Step.seqList [
    .copy rRoot reg4,.copy rItem reg5,.copy rKey rRoot,.copy reg21 rKey,
    .copy rPay rItem,.copy reg20 rPay]
  else Step.seqList [
    .copy rRoot reg5,.copy rKey rRoot,.copy reg5 rKey,.copy rItem reg6,
    .copy rPay rItem,.copy reg6 rPay,.copy reg21 reg4,.copy reg20 reg5]

structure Parked (l r : Wing) (m : Item) (g : Reg) : Prop where
  pivot : g reg18 = .ptr m.addr
  left : g reg19 = l.root
  lkey : g reg20 = l.key
  right : g reg21 = r.root
  rkey : g reg9 = r.key

variable {d h : ℕ} {l r : Wing} {m : Item} {a f : Rows} {g : Reg} {side : Bool}

theorem park_exec {v : NTree h} (io : Cursor l v r m g) :
    ∃ u, park.exec ⟨g,a⟩ = some ⟨u,a⟩ ∧ Parked l r m u ∧ u rRoot = .ptr v.rootAddr :=
  ⟨_,rfl,⟨io.pivot,io.left,io.lkey,io.right,io.rkey⟩,io.root⟩

theorem Parked.keep {b : Rows} {u : Reg} (io : Parked l r m g)
    (ex : (peelRoot side).exec ⟨g,a⟩ = some ⟨u,b⟩) : Parked l r m u := by
  have sv (i : Fin R) (ok : saves i (peelRoot side) = true) : u i = g i := saves_reg ok ex
  have good : saves reg18 (peelRoot side) = true ∧ saves reg19 (peelRoot side) = true ∧
      saves reg20 (peelRoot side) = true ∧ saves reg21 (peelRoot side) = true ∧
      saves reg9 (peelRoot side) = true := by cases side <;> decide
  obtain ⟨u1,u2,u3,u4,u5⟩ := good
  exact ⟨(sv _ u1).trans io.pivot,(sv _ u2).trans io.left,(sv _ u3).trans io.lkey,
    (sv _ u4).trans io.right,(sv _ u5).trans io.rkey⟩

variable {v : NTree (d+1)} (e : RootParts side v)

structure Packed (l r : Wing) (m : Item) (g : Reg) : Prop where
  pivot : g rPay = .ptr m.addr
  center : g rKey = .ptr e.rest.rootAddr
  next : g rItem = .ptr e.sep.addr
  far : g reg21 = (if side then l else r).root
  sep : g reg20 = (if side then l else r).key
  nil : g rNull = .nil

theorem pack_exec (io : Parked l r m g) (gl : g rRoot = .ptr e.leftAddr)
    (gr : g rKey = .ptr e.rightAddr) (gm : g rItem = .ptr e.sep.addr) (gn : g rNull = .nil) :
    ∃ u, (pack side).exec ⟨g,a⟩ = some ⟨u,a⟩ ∧ Packed e l r m u ∧
      u rRoot = (if side then .ptr e.piece.rootAddr else l.root) ∧
      u reg4 = (if side then r.root else .ptr e.piece.rootAddr) ∧
      u reg6 = (if side then r.key else l.key) := by
  cases side
  · exact ⟨_,rfl,⟨io.pivot,gr,gm,io.right,io.rkey,gn⟩,io.left,gl,io.lkey⟩
  · exact ⟨_,rfl,⟨io.pivot,gl,gm,io.left,io.lkey,gn⟩,gr,io.right,io.rkey⟩

theorem Packed.keep {u : Reg} (p : Packed e l r m g) (pin : ∀ i, Pinned i → u i = g i)
    (nil : u rNull = .nil) : Packed e l r m u := by
  constructor
  · exact (pin _ (by simp [Pinned])).trans p.pivot
  · exact (pin _ (by simp [Pinned])).trans p.center
  · exact (pin _ (by simp [Pinned])).trans p.next
  · exact (pin _ (by simp [Pinned])).trans p.far
  · exact (pin _ (by simp [Pinned])).trans p.sep
  · exact nil

theorem unpack_exec {t : NTree h} (p : Packed e l r m g) (rt : g rRoot = .ptr t.rootAddr) :
    ∃ u, (unpack side).exec ⟨g,a⟩ = some ⟨u,a⟩ ∧
      Cursor (if side then l else .full t e.sep) e.rest (if side then .full t e.sep else r) m u := by
  cases side
  · exact ⟨_,rfl,p.center,p.pivot,rt,p.next,p.far,p.sep,p.nil⟩
  · exact ⟨_,rfl,p.center,p.pivot,p.far,p.sep,rt,p.next,p.nil⟩
