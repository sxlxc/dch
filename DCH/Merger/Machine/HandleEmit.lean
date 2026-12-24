module

public import DCH.Merger.Machine.HandleAlign
import Mathlib.Tactic

/-! The three physical actions of the alignment loop. Each consumes one
or two real source cells and allocates one handle. The remaining cursors
are recovered from their input threads after allocation. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Alignment
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

inductive Group
  | left (p : Cell)
  | right (q : Cell)
  | both (p q : Cell)
deriving DecidableEq

def Group.owners : Group → Owners
  | .left p => ⟨some p,none⟩
  | .right q => ⟨none,some q⟩
  | .both p q => ⟨some p,some q⟩
def Group.primary : Group → Cell
  | .left p | .right p | .both p _ => p
def Group.action : Group → Action
  | .left _ => .left
  | .right _ => .right
  | .both _ _ => .both
def Group.Agrees : Group → Prop
  | .both p q => p.point=q.point
  | _ => True
def Group.before (g : Group) (d : Bool) (xs : List Cell) := (g.owners.atSide d).toList++xs

theorem Group.before_mem (g : Group) (d : Bool) (xs : List Cell) (q : Cell) (own : g.owners.atSide d=some q) :
    q∈g.before d xs := by simp [before,own]

theorem Group.point_eq (g : Group) (same : g.Agrees) {d c} (cur : g.owners.atSide d=some c) :
    c.point=g.primary.point := by cases g <;> cases d <;> simp_all [owners,Owners.atSide,Agrees,primary]

theorem Group.rows (g : Group) (same : g.Agrees) {h : Storage} {xs ys}
    (l : Chain h 1 (g.before false xs)) (r : Chain h 1 (g.before true ys)) : HasRows h g.primary.point g.owners := by
  intro d q own
  refine ⟨g.point_eq same own,?_⟩
  cases d
  · exact Chain.hasPayload l (g.before_mem _ _ _ own)
  · exact Chain.hasPayload r (g.before_mem _ _ _ own)

@[simp] theorem Group.select (g : Group) : g.owners.left.or g.owners.right=some g.primary := by cases g <;> rfl

def prepared (g : Group) (m : Memory) : Memory :=
  let regs := Function.update (Function.update m.regs 3 (m.regs 0)) 4 (m.regs 1)
  ⟨match g with
   | .left _ => Function.update regs 1 .nil
   | .right _ => Function.update regs 0 .nil
   | .both _ _ => regs,m.heap⟩

def created (g : Group) (m : Memory) (dir : ℕ) := made (prepared g m) g.primary.base dir g.owners

def moved (g : Group) (m : Memory) (dir : ℕ) (xs ys : List Cell) : Memory :=
  let n := created g m dir
  (n.set 0 (head xs)).set 1 (head ys)

theorem created_field (g : Group) (m : Memory) (dir : ℕ) {addr : ℕ} {f : Fin 9} {w : Word}
    (old : FingerTree.Code.read m.heap addr f=some w)
    (safe : (∀ d c, g.owners.atSide d=some c → addr≠c.addr) ∨ f≠2) :
    FingerTree.Code.read (created g m dir).heap addr f=some w := by
  let s := prepared g m
  let h := s.heap.insert s.fresh (handleRow g.primary.base dir g.owners)
  have ex : Extends s.heap h := Extends.insert _ _ _ s.fresh_absent
  change FingerTree.Code.read (backlink (backlink h s.fresh g.owners.left) s.fresh g.owners.right) addr f=some w
  rw [backlink_other _ _ g.owners.right _ _ (safe.imp_left (fun a => a true)),backlink_other _ _ g.owners.left _ _ (safe.imp_left (fun a => a false))]
  exact Extends.read ex old

theorem Group.emit_run (g : Group) (m : Memory) {dir : ℕ} (xs ys : List Cell) (same : g.Agrees)
    (input : Input m (g.before false xs) (g.before true ys) dir) (cx : Chain m.heap 1 (g.before false xs))
    (cy : Chain m.heap 1 (g.before true ys)) :
    let n := moved g m dir xs ys
    Run g.action.site 0 m n 16 (m.heap.keys.card+1) ∧ Input n xs ys dir ∧ n.heap.keys=insert m.fresh m.heap.keys ∧
      Valid n.heap m.fresh g.primary.point g.primary.base g.owners ∧ Backlinks n.heap m.fresh g.owners ∧
      FingerTree.Code.read n.heap m.fresh 8=some (.ptr dir) ∧ FingerTree.Code.read n.heap m.fresh 2=some .nil := by
  let s := prepared g m
  let l := g.owners.left.isSome
  let r := g.owners.right.isSome
  have prepOK : runOps m (prep l r)=some s := by cases g <;> simp [prep,s,prepared,l,r,owners,runOps,Op.apply,Function.update]
  have rx : s.regs 0=ptr (g.owners.left.map Cell.addr) := by
    have h := input.left
    cases g <;> first | rfl | simpa [s,prepared,Function.update,owners,head,ptr,before,Owners.atSide] using h
  have ry : s.regs 1=ptr (g.owners.right.map Cell.addr) := by
    have h := input.right
    cases g <;> first | rfl | simpa [s,prepared,Function.update,owners,head,ptr,before,Owners.atSide] using h
  have parent : s.regs 9=.ptr dir := by cases g <;> simpa [s,prepared,Function.update] using input.directory
  have rows := g.rows same cx cy
  have made_ := allocate_eval s rx ry parent g.select (fun d q cur => (rows d q cur).2.1)
  have owner_ := allocated_identity s (dir:=dir) rows g.select
  let z := created g m dir
  have sx : z.regs 3=head (g.before false xs) := by cases g <;> simpa [z,created,made,prepared,Function.update] using input.left
  have sy : z.regs 4=head (g.before true ys) := by cases g <;> simpa [z,created,made,prepared,Function.update] using input.right
  have links (b : Bool) (q : Cell) (cur : g.owners.atSide b=some q) :
      FingerTree.Code.read z.heap q.addr 1=some (head (if b then ys else xs)) := by
    apply created_field _ _ _ _ (.inr (by decide))
    cases b with
    | false =>
      change Chain m.heap 1 ((g.owners.atSide false).toList++xs) at cx
      rw [cur] at cx
      obtain ⟨row,lk,_,ne,_⟩ := cx
      simp [FingerTree.Code.read,lk,ne]
    | true =>
      change Chain m.heap 1 ((g.owners.atSide true).toList++ys) at cy
      rw [cur] at cy
      obtain ⟨row,lk,_,ne,_⟩ := cy
      simp [FingerTree.Code.read,lk,ne]
  have adv : runOps z (advance l r)=some (moved g m dir xs ys) := by
    cases g with
    | left p =>
      let n := z.set 0 (head xs)
      have a : (Op.read 3 1 0).apply z=some n := doRead z sx (links false p rfl)
      have cp : (Op.copy 4 1).apply n=some (n.set 1 (head ys)) := by
        simp [Op.apply,n,Memory.set,Function.update,sy,before,owners,Owners.atSide]
      simp [advance,l,r,owners,runOps,a,cp,n,moved]
      rfl
    | right q =>
      let n := z.set 0 (head xs)
      have a : (Op.copy 3 0).apply z=some n := by simp [Op.apply,n,Memory.set,sx,before,owners,Owners.atSide]
      have used := doRead (dst:=1) n (show n.regs 4=.ptr q.addr by simpa [n,Memory.set,Function.update,before,owners,Owners.atSide,head] using sy)
        (links true q rfl)
      simp [advance,l,r,owners,runOps,a,used,n,moved]
      rfl
    | both p q =>
      let n := z.set 0 (head xs)
      have a : (Op.read 3 1 0).apply z=some n := doRead z sx (links false p rfl)
      have w := doRead (dst:=1) n (show n.regs 4=.ptr q.addr by simpa [n,Memory.set,Function.update,before,owners,Owners.atSide,head] using sy)
        (links true q rfl)
      simp [advance,l,r,owners,runOps,a,w,n,moved]
      rfl
  have body : runOps m (emit l r)=some (moved g m dir xs ys) := by
    rw [emit,run_append,prepOK]; simp only [Option.bind_some,run_append]
    rw [made_]; exact adv
  have eff : (blocks g.action.site).ops=emit l r := by cases g <;> rfl
  have run := block blocks (b:=g.action.site) (dst:=0) (m:=m) (n:=moved g m dir xs ys) (eff ▸ body) (by cases g <;> rfl)
  refine ⟨run.weaken ?_ ?_,⟨by simp [moved,Memory.set,Function.update],by simp [moved,Memory.set],?_,?_⟩,?_,owner_⟩
  · rw [eff]; cases g <;> simp [emit,l,r,owners,prep,allocateOps,backCode,advance]
  · rw [eff]
    cases g <;> simp [emit,l,r,owners,prep,allocateOps,advance,backCode,Op.allocations]
  · cases g <;> simpa [moved,created,made,prepared,Memory.set,Function.update] using input.zero
  · cases g <;> simpa [moved,created,made,prepared,Memory.set,Function.update] using input.directory
  · simp [moved,created,made,backlink_keys,insertKeys,Memory.set,prepared,Memory.fresh]

end DCH.Merger.Physical.SharedHandle.Alignment
