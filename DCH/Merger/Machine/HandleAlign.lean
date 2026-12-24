module

public import DCH.Merger.Machine.HandleIdentity
import Mathlib.Tactic

/-! Stream the two monotone inputs by column. Equal coordinates consume
both heads in one allocation. Distinct points in the same column visit
the left occurrence first. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Alignment
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

inductive Action | left | right | both | stop deriving DecidableEq

def Action.site : Action → Fin 10
  | .left => 6
  | .right => 7
  | .both => 8
  | .stop => 9

def choose : List Cell → List Cell → Action
  | [],[] => .stop
  | [],_::_ => .right
  | _::_,[] => .left
  | p::_,q::_ => if p.point=q.point then .both else if q.point.1<p.point.1 then .right else .left

def prep (left right : Bool) : List Op :=
  [.copy 0 3,.copy 1 4] ++ (if left then [] else [.clear 0]) ++ (if right then [] else [.clear 1])
def advance (left right : Bool) : List Op :=
  [(if left then .read 3 1 0 else .copy 3 0),(if right then .read 4 1 1 else .copy 4 1)]
def emit (left right : Bool) := prep left right ++ (allocateOps left right ++ advance left right)

def blocks (b : Fin 10) : Block (Fin 10) := match b.val with
  | 0 => ⟨[],.equal 0 2 1 2⟩
  | 1 => ⟨[],.equal 1 2 9 7⟩
  | 2 => ⟨[],.equal 1 2 6 3⟩
  | 3 => ⟨[.read 0 0 5,.read 1 0 6,.read 5 0 7,.read 6 0 8],.less 8 7 7 4⟩
  | 4 => ⟨[],.less 7 8 6 5⟩
  | 5 => ⟨[.read 5 1 7,.read 6 1 8],.equal 7 8 8 6⟩
  | 6 => ⟨emit true false,.go 0⟩
  | 7 => ⟨emit false true,.go 0⟩
  | 8 => ⟨emit true true,.go 0⟩
  | _ => ⟨[],.stop⟩

abbrev At (b : Fin 10) (m : Memory) := state blocks (entry blocks b) m
abbrev Run (b c : Fin 10) (m n : Memory) (time peak : ℕ) := Trace (machine blocks) (At b m) (At c n) time peak

structure Input (m : Memory) (xs ys : List Cell) (dir : ℕ) : Prop where
  left : m.regs 0=head xs
  right : m.regs 1=head ys
  zero : m.regs 2=.nil
  directory : m.regs 9=.ptr dir

private theorem jump (m : Memory) (b t : Fin 10) (no : (blocks b).ops=[]) (j : (blocks b).jump.target m=some t) :
    Run b t m m 1 m.heap.keys.card := by simpa [no] using block blocks (m:=m) (n:=m) (by rw [no]; rfl) j

theorem dispatch (m : Memory) {xs ys : List Cell} {dir : ℕ} (inp : Input m xs ys dir)
    (cx : Chain m.heap 1 xs) (cy : Chain m.heap 1 ys) :
    ∃ n, Run 0 (choose xs ys).site m n 11 m.heap.keys.card ∧ n.heap=m.heap ∧ Input n xs ys dir := by
  have r0 := jump m 0 (if head xs=.nil then 1 else 2) rfl (by simp [blocks,Jump.target,inp.left,inp.zero])
  cases xs with
  | nil =>
    have r1 := jump m 1 (if head ys=.nil then 9 else 7) rfl (by simp [blocks,Jump.target,inp.right,inp.zero])
    have go := (show Run 0 1 m m 1 m.heap.keys.card by simpa [head] using r0).then_ r1
    cases ys <;> exact ⟨m,by simpa [head,choose,Action.site] using go.weaken (show 1+1≤11 by decide) (le_refl _),rfl,inp⟩
  | cons p ps =>
    have r2 := jump m 2 (if head ys=.nil then 6 else 3) rfl (by simp [blocks,Jump.target,inp.right,inp.zero])
    have go := (show Run 0 2 m m 1 m.heap.keys.card by simpa [head] using r0).then_ r2
    cases ys with
    | nil => exact ⟨m,by simpa [head,choose,Action.site] using go.weaken (show 1+1≤11 by decide) (le_refl _),rfl,inp⟩
    | cons q qs =>
      have to3 : Run 0 3 m m 2 m.heap.keys.card := by simpa [head] using go
      obtain ⟨pr,pl,pb,_,⟨br,bl,px,py⟩,_⟩ := cx
      obtain ⟨qr,ql,qb,_,⟨cr,cl,qx,qy⟩,_⟩ := cy
      let n := (((m.set 5 (.ptr p.base)).set 6 (.ptr q.base)).set 7 (.scalar p.point.1)).set 8 (.scalar q.point.1)
      have reads (b : Fin 10) (j : (blocks 3).jump.target n=some b) : Run 3 b m n 5 m.heap.keys.card := by
        have h := block blocks (b:=3) (dst:=b) (m:=m) (n:=n) (by
          simp [blocks,runOps,Op.apply,inp.left,inp.right,head,pl,ql,pb,qb,bl,cl,px,qx,n,Memory.set,Function.update]) j
        simpa [blocks,Op.allocations] using h
      have n_in : Input n (p::ps) (q::qs) dir := by
        constructor <;> simpa [n,Memory.set,Function.update] using (by first | exact inp.left | exact inp.right | exact inp.zero | exact inp.directory)
      have nh : n.heap=m.heap := rfl
      by_cases lt₁ : q.point.1<p.point.1
      · have ne : p.point≠q.point := fun e => lt₁.ne (congrArg Prod.fst e).symm
        have hit := reads 7 (by simp [blocks,Jump.target,n,Memory.set,Function.update,lt₁])
        exact ⟨n,by simpa [choose,ne,lt₁,Action.site] using (to3.then_ hit).weaken (show 2+5≤11 by decide) (le_refl _),nh,n_in⟩
      · have step_ := reads 4 (by simp [blocks,Jump.target,n,Memory.set,Function.update,lt₁])
        by_cases lt₂ : p.point.1<q.point.1
        · have ne : p.point≠q.point := fun e => lt₂.ne (congrArg Prod.fst e)
          have hit := jump n 4 6 rfl (by simp [blocks,Jump.target,n,Memory.set,Function.update,lt₂])
          exact ⟨n,by simpa [choose,ne,lt₁,Action.site,nh] using ((to3.then_ step_).then_ hit).weaken (show 2+5+1≤11 by decide) (le_refl _),nh,n_in⟩
        · have hit := jump n 4 5 rfl (by simp [blocks,Jump.target,n,Memory.set,Function.update,lt₂])
          let z := (n.set 7 (.scalar p.point.2)).set 8 (.scalar q.point.2)
          have body : runOps n (blocks 5).ops=some z := by
            simp [blocks,runOps,Op.apply,n,z,Memory.set,Function.update,bl,cl,py,qy]
          have zx : p.point.1=q.point.1 := le_antisymm (le_of_not_gt lt₁) (le_of_not_gt lt₂)
          have test (b : Fin 10) (j : (blocks 5).jump.target z=some b) : Run 5 b n z 3 m.heap.keys.card := by
            simpa [blocks,Op.allocations,nh] using block blocks body j
          have last := test (choose (p::ps) (q::qs)).site (by
            by_cases eq : p.point.2=q.point.2
            · simp [choose,Prod.ext zx eq,Action.site,blocks,Jump.target,z,Memory.set,Function.update]
            · have ne : p.point≠q.point := fun e => eq (congrArg Prod.snd e)
              simp [choose,ne,eq,lt₁,Action.site,blocks,Jump.target,z,Memory.set,Function.update])
          have z_in : Input z (p::ps) (q::qs) dir := by
            constructor <;> simpa [z,Memory.set,Function.update] using (by first | exact n_in.left | exact n_in.right | exact n_in.zero | exact n_in.directory)
          exact ⟨z,by simpa [nh] using (((to3.then_ step_).then_ hit).then_ last),rfl,z_in⟩

end DCH.Merger.Physical.SharedHandle.Alignment
