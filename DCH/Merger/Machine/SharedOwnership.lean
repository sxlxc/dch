module

public import DCH.Merger.Machine.SharedHandle
import Mathlib.Tactic

/-! Retain a public union locator at the same address when either source
still owns its coordinate. Prefer the old caller base whenever either
current occurrence still owns it. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

def preferred (o : Owners) (old : ℕ) : Option Cell := match o.left,o.right with
  | none,r => r
  | some l,none => some l
  | some l,some r => if l.base=old then some l else some r

theorem preferred_member {o : Owners} {old} {c : Cell} (eq : preferred o old=some c) :
    ∃ d, o.atSide d=some c := by
  rcases o with ⟨l,r⟩
  cases l <;> cases r <;> simp [preferred] at eq
  all_goals try first | exact ⟨false,eq ▸ rfl⟩ | exact ⟨true,eq ▸ rfl⟩
  split at eq
  · exact ⟨false,eq ▸ rfl⟩
  · exact ⟨true,eq ▸ rfl⟩

theorem preferred_old {o : Owners} {old : ℕ} (survives : o.owns old) : (preferred o old).map Cell.base=some old := by
  obtain ⟨d,c,at_,eq⟩ := survives
  rcases o with ⟨l,r⟩
  cases d <;> cases l <;> cases r <;> simp_all [Owners.atSide,preferred]
  split <;> simp_all

theorem preferred_none {o : Owners} {old : ℕ} (none_ : preferred o old=none) : o.left=none ∧ o.right=none := by
  rcases o with ⟨l,r⟩; cases l <;> cases r <;> simp_all [preferred]
  split at none_ <;> contradiction

def reconcile (b : Fin 8) : Block (Fin 8) := match b.val with
  | 0 => ⟨[.clear 2,.read 0 3 3,.read 0 4 4,.read 0 0 5],.equal 3 2 1 2⟩
  | 1 => ⟨[],.equal 4 2 6 4⟩
  | 2 => ⟨[.read 3 0 6],.equal 6 5 3 5⟩
  | 3 => ⟨[.put ⟨0,0,6⟩],.go 7⟩
  | 4 => ⟨[.read 4 0 6,.put ⟨0,0,6⟩],.go 7⟩
  | 5 => ⟨[],.equal 4 2 3 4⟩
  | 6 => ⟨[.release 0],.go 7⟩
  | _ => ⟨[],.stop⟩

def resulting (h : Storage) (handle : ℕ) (c : Option Cell) :=
  match c with
  | none => h.erase handle
  | some u => setField h handle 0 (.ptr u.base)

abbrev At (b : Fin 8) (m : Memory) := state reconcile (entry reconcile b) m
abbrev HandleWalk (b c : Fin 8) (m n : Memory) (k : ℕ) := Trace (machine reconcile) (At b m) (At c n) k m.heap.keys.card

private theorem go (m : Memory) (b t : Fin 8) (empty : (reconcile b).ops=[]) (j : Jump.target (reconcile b).jump m=some t) :
    HandleWalk b t m m 1 := by
  have h := block reconcile (b:=b) (dst:=t) (m:=m) (n:=m) (by rw [empty]; rfl) j
  simpa [empty] using h

private theorem finish (m : Memory) {handle base : ℕ} (start : m.regs 0=.ptr handle) (alive : handle∈m.heap.keys)
    (chosen : m.regs 6=.ptr base) :
    let n : Memory := {m with heap:=setField m.heap handle 0 (.ptr base)}
    HandleWalk 3 7 m n 2 := by
  have w := doWrite (field:=0) (src:=6) m start alive
  rw [chosen] at w
  have h := block reconcile (b:=3) (dst:=7) (m:=m) (n:={m with heap:=setField m.heap handle 0 (.ptr base)})
    (by simp [reconcile,runOps,w]) rfl
  simpa [reconcile,Op.allocations] using h

private theorem finishRight (m : Memory) {handle : ℕ} {c : Cell} (start : m.regs 0=.ptr handle)
    (alive : handle∈m.heap.keys) (right : m.regs 4=.ptr c.addr) (payload : FingerTree.Code.read m.heap c.addr 0=some (.ptr c.base)) :
    ∃ n, HandleWalk 4 7 m n 3 ∧ n.heap=setField m.heap handle 0 (.ptr c.base) := by
  let z := m.set 6 (.ptr c.base)
  have r : (Op.read 4 0 6).apply m=some z := doRead m right payload
  have w := doWrite (field:=0) (src:=6) z (show z.regs 0=.ptr handle by simpa [z,Memory.set,Function.update] using start) alive
  have six : z.regs 6=.ptr c.base := by simp [z,Memory.set]
  rw [six] at w
  have h := block reconcile (b:=4) (dst:=7) (m:=m) (n:={z with heap:=setField m.heap handle 0 (.ptr c.base)})
    (by simp [reconcile,runOps,r,z,Memory.set] at *; assumption) rfl
  exact ⟨_,by simpa [reconcile,Op.allocations] using h,rfl⟩

theorem reconcile_run (m : Memory) {handle old : ℕ} {o : Owners} (start : m.regs 0=.ptr handle)
    (fields : Fields m.heap handle old o)
    (payload : ∀ d c, o.atSide d=some c → FingerTree.Code.read m.heap c.addr 0=some (.ptr c.base)) :
    ∃ n, HandleWalk 0 7 m n 11 ∧ n.heap=resulting m.heap handle (preferred o old) := by
  let z := (((m.set 2 .nil).set 3 (ptr (o.left.map Cell.addr))).set 4 (ptr (o.right.map Cell.addr))).set 5 (.ptr old)
  obtain ⟨row,lk,oldBase⟩ := fetch fields.primary
  have live : handle∈m.heap.keys := Finmap.mem_of_lookup_eq_some lk
  have l : row 3=ptr (o.left.map Cell.addr) := by simpa [side,Owners.atSide,FingerTree.Code.read,lk] using fields.shell false
  have r : row 4=ptr (o.right.map Cell.addr) := by simpa [side,Owners.atSide,FingerTree.Code.read,lk] using fields.shell true
  have cap : z.heap=m.heap := rfl
  have zero : z.regs 0=.ptr handle := by simpa [z,Memory.set,Function.update] using start
  have enter (b : Fin 8) (j : Jump.target (reconcile 0).jump z=some b) : HandleWalk 0 b m z 5 := by
    have h := block reconcile (b:=0) (dst:=b) (m:=m) (n:=z)
      (by simp [reconcile,runOps,Op.apply,start,lk,l,r,oldBase,z,Memory.set,Function.update]) j
    simpa [reconcile,Op.allocations] using h
  cases hl : o.left with
  | none =>
    have first := enter 1 (by simp [reconcile,Jump.target,z,Memory.set,Function.update,hl,ptr])
    cases hr : o.right with
    | none =>
      have test := go z 1 6 rfl (by simp [reconcile,Jump.target,z,Memory.set,Function.update,hr,ptr])
      let n : Memory := {z with heap:=m.heap.erase handle}
      have del_ := block reconcile (b:=6) (dst:=7) (m:=z) (n:=n) (by
        simp [reconcile,runOps,Op.apply,zero,cap,n,Finmap.mem_keys.mp live]) rfl
      exact ⟨n,((first.then_ test).then_ del_).weaken (by simp [reconcile]) (by simp [cap,reconcile,Op.allocations]),
        by simp [n,resulting,preferred,hl,hr]⟩
    | some u =>
      have test := go z 1 4 rfl (by simp [reconcile,Jump.target,z,Memory.set,Function.update,hr,ptr])
      obtain ⟨n,done_,eq⟩ := finishRight z zero live (by simp [z,Memory.set,Function.update,hr,ptr])
        (payload true u (by simpa [Owners.atSide] using hr))
      exact ⟨n,((first.then_ test).then_ done_).weaken (by decide) (by simp [cap]),by simpa [preferred,hl,hr,resulting,cap] using eq⟩
  | some u =>
    have first := enter 2 (by simp [reconcile,Jump.target,z,Memory.set,Function.update,hl,ptr])
    let a := z.set 6 (.ptr u.base)
    have load : (Op.read 3 0 6).apply z=some a := doRead z (by simp [z,Memory.set,Function.update,hl,ptr])
      (payload false u (by simpa [Owners.atSide] using hl))
    have readLeft (b : Fin 8) (j : Jump.target (reconcile 2).jump a=some b) : HandleWalk 2 b z a 2 := by
      have h := block reconcile (b:=2) (dst:=b) (m:=z) (n:=a) (by simp [reconcile,runOps,load]) j
      simpa [reconcile,Op.allocations] using h
    have acap : a.heap=m.heap := rfl
    have ah : a.regs 0=.ptr handle := by simpa [a,Memory.set,Function.update] using zero
    have done_ := finish a ah live (show a.regs 6=.ptr u.base by simp [a,Memory.set])
    by_cases same : u.base=old
    · have read_ := readLeft 3 (by simp [reconcile,Jump.target,a,z,Memory.set,Function.update,same])
      refine ⟨_,((first.then_ read_).then_ done_).weaken (by decide) (by simp [cap,acap]),?_⟩
      cases hr : o.right <;> simp [preferred,hl,hr,same,resulting,acap]
    · have read_ := readLeft 5 (by simp [reconcile,Jump.target,a,z,Memory.set,Function.update,same])
      cases hr : o.right with
      | none =>
        have test := go a 5 3 rfl (by simp [reconcile,Jump.target,a,z,Memory.set,Function.update,hr,ptr])
        exact ⟨_,(((first.then_ read_).then_ test).then_ done_).weaken (by decide) (by simp [acap,cap]),
          by simp [preferred,hl,hr,resulting,acap]⟩
      | some v =>
        have test := go a 5 4 rfl (by simp [reconcile,Jump.target,a,z,Memory.set,Function.update,hr,ptr])
        obtain ⟨n,commit,eq⟩ := finishRight a ah live (by simp [a,z,Memory.set,Function.update,hr,ptr])
          (payload true v (by simpa [Owners.atSide] using hr))
        exact ⟨n,(((first.then_ read_).then_ test).then_ commit).weaken (by decide) (by simp [acap,cap]),
          by simpa [preferred,hl,hr,same,resulting,acap] using eq⟩

end DCH.Merger.Physical.SharedHandle
