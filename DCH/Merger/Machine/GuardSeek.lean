module

public import DCH.Merger.GuardedRenewal
public import DCH.Merger.Machine.ShellIncidence
import Mathlib.Tactic

/-! Follow the clipped outer thread from its incident edit row to the
nearest directional equality or ray handle. Marker links are stored in
fields two and three, and row links in fields one and eight. The public
packet and directory registers are preserved. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.GuardSeek
open PointerMachine FingerTree.Code FingerTree.Code.Flow
variable {S V : Finset Point} {G : Finset Shortcut}
local notation "End" => SiteEnd S V G

structure Row (S V : Finset Point) (G : Finset Shortcut) where
  addr : ℕ
  column : ℝ
  guard : Option (SiteEnd S V G)

local notation "R" => Row S V G

def head : List R → Word | [] => .nil | r::_ => .ptr r.addr

def markWord (loc : End → ℕ) : Option End → Word | none => .nil | some p => .ptr (loc p)

def markField (rev : Bool) : Fin 9 := if rev then 3 else 2

def threadField (rev : Bool) : Fin 9 := if rev then 1 else 8

def Thread (h : Storage) (rev : Bool) (loc : End → ℕ) : List R → Prop
  | [] => True
  | a::xs => FingerTree.Code.read h a.addr (markField rev)=some (markWord loc a.guard) ∧
      FingerTree.Code.read h a.addr (threadField rev)=some (head xs) ∧ Thread h rev loc xs

def skips : List R → List R
  | [] => []
  | a::xs => if a.guard.isSome then [] else a::skips xs

def found : List R → Option R
  | [] => none
  | a::xs => if a.guard.isSome then some a else found xs

def blocks (rev : Bool) (i : Fin 5) : Block (Fin 5) := match i.val with
  | 0 => ⟨[.clear 3],.equal 0 3 4 1⟩
  | 1 => ⟨[.read 0 (markField rev) 2],.equal 2 3 2 3⟩
  | 2 => ⟨[.read 0 (threadField rev) 0],.equal 0 3 4 1⟩
  | 3 => ⟨[.copy 0 4,.copy 2 0],.go 4⟩
  | _ => ⟨[],.stop⟩

abbrev At (d : Bool) (b : Fin 5) (m : Memory) := state (blocks d) (entry (blocks d) b) m

def Preserves (m n : Memory) := n.heap=m.heap ∧ ∀ i : Fin 10, (i=1 ∨ 5 ≤ i.val) → n.regs i=m.regs i

private theorem set_keep (m : Memory) (j : Fin 10) (w : Word) (j1 : j≠1) (j5 : j.val<5) :
    Preserves m (m.set j w) := by
  refine ⟨rfl,?_⟩
  intro i h
  have diff : i≠j := by omega
  simp [Memory.set,Function.update,diff]

private theorem same (m n : Memory) (h : Preserves m n) (k : Memory) (f : Preserves n k) : Preserves m k :=
  ⟨f.1.trans h.1,fun i j => (f.2 i j).trans (h.2 i j)⟩

theorem seek (d : Bool) (loc : End→ℕ) (xs : List R) (m : Memory) (chain : Thread m.heap d loc xs) (arg : m.regs 0=head xs) :
    ∃ n : Memory, Trace (machine (blocks d)) (At d 0 m) (At d 4 n) (4*(skips xs).length+7) m.heap.keys.card ∧
      Preserves m n ∧ n.regs 0=markWord loc ((found xs).bind Row.guard) ∧ ∀ r, found xs=some r → n.regs 4=.ptr r.addr := by
  let u : Memory := m.set 3 .nil
  have init := block (blocks d) (b:=0) (dst:=if xs.isEmpty then 4 else 1)
    (show runOps m ((blocks d) 0).ops=some u by rfl)
    (show ((blocks d) 0).jump.target u=some (if xs.isEmpty then 4 else 1) by
      cases xs <;> simp [blocks,Jump.target,u,Memory.set,Function.update,arg,head])
  have initial : Preserves m u := set_keep _ _ _ (by decide) (by decide)
  have loop (z : R) (zs : List R) (start : Memory) (src : Thread start.heap d loc (z::zs))
      (root : start.regs 0=.ptr z.addr) (nil : start.regs 3=.nil) :
      ∃ n : Memory, Trace (machine (blocks d)) (At d 1 start) (At d 4 n) (4*(skips (z::zs)).length+5) start.heap.keys.card ∧
        Preserves start n ∧ n.regs 0=markWord loc ((found (z::zs)).bind Row.guard) ∧
        ∀ r, found (z::zs)=some r → n.regs 4=.ptr r.addr := by
    induction zs generalizing z start with
    | nil | cons y ys ih =>
      all_goals
        obtain ⟨marked,next,rest⟩ := src
        obtain ⟨rm,lm,vm⟩ := fetch marked
        obtain ⟨rn,ln,vn⟩ := fetch next
        let a := start.set 2 (markWord loc z.guard)
        have read := block (blocks d) (b:=1) (dst:=if z.guard.isSome then 3 else 2)
          (show runOps start ((blocks d) 1).ops=some a by simp [blocks,runOps,Op.apply,root,lm,vm,a,Memory.set])
          (show ((blocks d) 1).jump.target a=some (if z.guard.isSome then 3 else 2) by
            cases hg : z.guard <;> simp [blocks,Jump.target,a,Memory.set,Function.update,markWord,hg,nil])
        have ca : Preserves start a := set_keep _ _ _ (by decide) (by decide)
        cases hg : z.guard with
        | some p =>
          let b := (a.set 4 (.ptr z.addr)).set 0 (.ptr (loc p))
          have finish_ := block (blocks d) (b:=3) (dst:=4)
            (show runOps a ((blocks d) 3).ops=some b by simp [blocks,b,a,runOps,Op.apply,Memory.set,Function.update,root,hg,markWord])
            (by rfl)
          simp only [hg,Option.isSome_some,↓reduceIte] at read
          have ca' : Preserves a b := same _ _ (set_keep _ _ _ (by decide) (by decide)) _ (set_keep _ _ _ (by decide) (by decide))
          refine ⟨b,(read.then_ finish_).weaken (by simp [blocks,skips,hg]) (by simp [blocks,Op.allocations,a,Memory.set]),
            same _ _ ca _ ca',by simp [found,hg,b,markWord,Memory.set,Function.update],?_⟩
          intro r h; simp only [found,hg,Option.isSome_some,↓reduceIte,Option.some.injEq] at h
          simp [b,Memory.set,Function.update,←h]
        | none =>
          simp only [hg,Option.isSome_none] at read
          first
            | fail_if_success (have _ := ih)
              have move := block (blocks d) (b:=2) (dst:=4)
                (show runOps a ((blocks d) 2).ops=some (a.set 0 .nil) by simp [blocks,a,runOps,Op.apply,Memory.set,Function.update,root,ln,vn,head])
                (show ((blocks d) 2).jump.target (a.set 0 .nil)=some 4 by simp [blocks,Jump.target,a,Memory.set,Function.update,nil])
              let final := a.set 0 .nil
              have cf : Preserves a final := set_keep _ _ _ (by decide) (by decide)
              exact ⟨final,(read.then_ move).weaken (by simp [blocks,skips,hg]) (by simp [blocks,Op.allocations,a,Memory.set]),same _ _ ca _ cf,
                by simp [final,found,hg,markWord,Memory.set,Function.update],by simp [found,hg]⟩
            | let nextM := a.set 0 (.ptr y.addr)
              have move := block (blocks d) (b:=2) (dst:=1)
                (show runOps a ((blocks d) 2).ops=some nextM by simp [blocks,nextM,a,runOps,Op.apply,Memory.set,Function.update,root,ln,vn,head])
                (show ((blocks d) 2).jump.target nextM=some 1 by simp [blocks,Jump.target,nextM,a,Memory.set,Function.update,nil])
              have cf : Preserves a nextM := set_keep _ _ _ (by decide) (by decide)
              obtain ⟨n,trace,pr,ret,row⟩ := ih y nextM rest (by simp [nextM,Memory.set,Function.update]) (by simp [nextM,a,Memory.set,Function.update,nil])
              refine ⟨n,((read.then_ move).then_ trace).weaken (by simp [blocks,skips,hg]; omega) (by simp [blocks,Op.allocations,nextM,a,Memory.set]),
                same _ _ ca _ (same _ _ cf _ pr),?_,?_⟩
              · simpa only [found,hg,Option.isSome_none,Bool.false_eq_true,↓reduceIte] using ret
              · simpa only [found,hg,Option.isSome_none,Bool.false_eq_true,↓reduceIte] using row
  cases xs with
  | nil => exact ⟨u,init.weaken (by simp [blocks,skips]) (by simp [blocks,Op.allocations]),initial,by simpa [head,found,markWord,u,Memory.set,Function.update] using arg,by simp [found]⟩
  | cons z zs =>
    obtain ⟨n,tr,h,result,match_⟩ := loop z zs u chain (by simpa [u,Memory.set,Function.update,head] using arg) (by simp [u,Memory.set,Function.update])
    refine ⟨n,(init.then_ tr).weaken (by simp [blocks]; omega) (by simp [blocks,Op.allocations,u,Memory.set]),same _ _ initial _ h,result,match_⟩

end DCH.Merger.Physical.GuardSeek
