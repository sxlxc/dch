module

public import DCH.Merger.Machine.HandleEdit
import Mathlib.Data.List.TakeWhile
import Mathlib.Tactic

/-! Discover equal-coordinate opposite occurrences by advancing a physical
finger. The finger stops at the first column at or to the right of the new
point, including when the two ordinates in that column differ. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Partners
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice
open scoped Classical

def blocks (b : Fin 11) : Block (Fin 11) := match b.val with
  | 0 => ⟨[],.equal 0 2 10 1⟩
  | 1 => ⟨[.read 0 0 3,.read 3 0 4,.read 3 1 5],.go 2⟩
  | 2 => ⟨[],.equal 1 2 8 3⟩
  | 3 => ⟨[.read 1 0 6,.read 6 0 7],.less 7 4 4 5⟩
  | 4 => ⟨[.read 1 1 1],.go 2⟩
  | 5 => ⟨[],.equal 7 4 6 8⟩
  | 6 => ⟨[.read 6 1 7],.equal 7 5 7 8⟩
  | 7 => ⟨[.put ⟨0,5,1⟩],.go 9⟩
  | 8 => ⟨[.put ⟨0,5,2⟩],.go 9⟩
  | 9 => ⟨[.read 0 1 0],.go 0⟩
  | _ => ⟨[],.stop⟩

abbrev At (b : Fin 11) (m : Memory) := state blocks (entry blocks b) m
abbrev Walk (a b : Fin 11) (m n : Memory) (t : ℕ) := Trace (machine blocks) (At a m) (At b n) t m.heap.keys.card

def rest (p : Point) (ys : List Cell) := ys.dropWhile (fun v => decide (v.point.1<p.1))
def hit (p : Point) (ys : List Cell) := ys.head?.filter (fun v => decide (v.point=p))
def site (v : Option Cell) : Fin 11 := if v.isSome then 7 else 8

structure Finger (m : Memory) (xs ys : List Cell) : Prop where
  packet : m.regs 0=head xs
  other : m.regs 1=head ys
  zero : m.regs 2=.nil

structure Comparing (m : Memory) (q : Cell) (ys : List Cell) : Prop where
  current : m.regs 0=.ptr q.addr
  other : m.regs 1=head ys
  zero : m.regs 2=.nil
  x : m.regs 4=.scalar q.point.1
  y : m.regs 5=.scalar q.point.2

theorem begin_ (m : Memory) (q : Cell) (xs ys : List Cell) (f : Finger m (q::xs) ys) (ok : HasPayload m.heap q) :
    ∃ s, Walk 0 2 m s 5 ∧ s.heap=m.heap ∧ Comparing s q ys ∧ s.regs 9=m.regs 9 := by
  obtain ⟨r,lk,v⟩ := fetch ok.1
  obtain ⟨c,cl,x,y⟩ := ok.2
  let s := ((m.set 3 (.ptr q.base)).set 4 (.scalar q.point.1)).set 5 (.scalar q.point.2)
  have start := block blocks (b:=0) (dst:=1) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,f.packet,f.zero,head])
  have reads := block blocks (b:=1) (dst:=2) (m:=m) (n:=s)
    (by simp [blocks,runOps,Op.apply,s,f.packet,head,lk,v,cl,x,y,Memory.set,Function.update]) rfl
  exact ⟨s,by simpa [blocks,Op.allocations] using start.then_ reads,rfl,
    by constructor <;> simp [s,Memory.set,Function.update,f.packet,f.other,f.zero,head],by simp [s,Memory.set,Function.update]⟩

theorem probe (m : Memory) (q : Cell) (ys : List Cell) (inp : Comparing m q ys) (cy : Chain m.heap 1 ys) :
    let tail := rest q.point ys
    ∃ s, Walk 2 (site (hit q.point tail)) m s (6*(ys.length-tail.length)+7) ∧
      s.heap=m.heap ∧ Comparing s q tail ∧ s.regs 9=m.regs 9 := by
  induction ys generalizing m with
  | nil =>
    have done_ := block blocks (b:=2) (dst:=8) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,inp.other,head,inp.zero])
    refine ⟨m,?_,rfl,inp,rfl⟩
    simpa [blocks,rest,site,hit] using done_.weaken (show (blocks 2).ops.length+1≤7 by decide) (le_refl _)
  | cons v vs ih =>
    obtain ⟨r,lk,rbase,next,⟨c,cl,x,y⟩,ct⟩ := cy
    let s := (m.set 6 (.ptr v.base)).set 7 (.scalar v.point.1)
    have input : Comparing s q (v::vs) := by
      constructor <;> simp [s,Memory.set,Function.update,inp.current,inp.other,inp.zero,inp.x,inp.y]
    have at3 := block blocks (b:=2) (dst:=3) (m:=m) (n:=m) rfl (by simp [blocks,Jump.target,inp.other,head,inp.zero])
    have test (b : Fin 11) (j : Jump.target (blocks 3).jump s=some b) :=
      block blocks (b:=3) (dst:=b) (m:=m) (n:=s) (by simp [blocks,runOps,Op.apply,s,inp.other,head,lk,rbase,cl,x,Memory.set,Function.update]) j
    have nine : s.regs 9=m.regs 9 := by simp [s,Memory.set,Function.update]
    by_cases lt : v.point.1<q.point.1
    · have take := test 4 (by simp [blocks,Jump.target,s,Memory.set,Function.update,inp.x,lt])
      let t := s.set 1 (head vs)
      have skip := block blocks (b:=4) (dst:=2) (m:=s) (n:=t) (by
        simp [blocks,runOps,Op.apply,t,input.other,head,show s.heap=m.heap from rfl,lk,next]; rfl) rfl
      have loop : Walk 2 2 m t 6 := by simpa [blocks,Op.allocations,s,Memory.set] using (at3.then_ take).then_ skip
      have ti : Comparing t q vs := by constructor <;> simp [t,Memory.set,Function.update,input.current,input.zero,input.x,input.y]
      obtain ⟨z,tr,sz,iz,nz⟩ := ih t ti ct
      have r : rest q.point (v::vs)=rest q.point vs := by simp [rest,lt]
      have bound : (rest q.point vs).length≤vs.length := List.length_dropWhile_le ..
      rw [r]
      exact ⟨z,by simpa [t,s,Memory.set] using (loop.then_ tr).weaken (show 6+(6*(vs.length-(rest q.point vs).length)+7)≤6*((v::vs).length-(rest q.point vs).length)+7 by simp only [List.length_cons]; omega) (le_refl _),
        sz,iz,nz.trans (by simpa [t,Memory.set,Function.update] using nine)⟩
    · have leave := test 5 (by simp [blocks,Jump.target,s,Memory.set,Function.update,inp.x,lt])
      have r : rest q.point (v::vs)=v::vs := by simp [rest,lt]
      rw [r]
      have to5 : Walk 2 5 m s 4 := by simpa [blocks,Op.allocations] using at3.then_ leave
      have cmp (b : Fin 11) (j : Jump.target (blocks 5).jump s=some b) :=
        block blocks (b:=5) (dst:=b) (m:=s) (n:=s) rfl j
      by_cases eq : v.point.1=q.point.1
      · have advance := cmp 6 (by simp [blocks,Jump.target,s,Memory.set,Function.update,inp.x,eq])
        let t := s.set 7 (.scalar v.point.2)
        have end_ := block blocks (b:=6) (dst:=site (hit q.point (v::vs))) (m:=s) (n:=t) (by
          simp [blocks,runOps,Op.apply,t,s,Memory.set,Function.update,cl,y]) (by
          by_cases yy : v.point.2=q.point.2
          · simp [blocks,Jump.target,t,s,Memory.set,Function.update,inp.y,site,hit,Prod.ext eq yy]
          · have ne : v.point≠q.point := fun e => yy (congrArg Prod.snd e)
            simp [blocks,Jump.target,t,s,Memory.set,Function.update,inp.y,site,hit,ne,yy])
        exact ⟨t,by simpa [blocks,Op.allocations,s,Memory.set] using (to5.then_ advance).then_ end_,rfl,
          by constructor <;> simp [t,Memory.set,Function.update,input.current,input.other,input.zero,input.x,input.y],
          by simpa [t,Memory.set,Function.update] using nine⟩
      · have stop := cmp 8 (by simp [blocks,Jump.target,s,Memory.set,Function.update,inp.x,eq])
        have ne : v.point≠q.point := fun e => eq (congrArg Prod.fst e)
        exact ⟨s,by simpa [site,hit,ne,blocks,Op.allocations,s,Memory.set] using
          (to5.then_ stop).weaken (show _≤7 by decide) (le_refl _),rfl,input,nine⟩

end DCH.Merger.Physical.SharedHandle.Partners
