module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Pull
import Mathlib.Tactic

/-! Scan through the right guard. A hit ends the loop immediately. Reaching the guard without a hit certifies that there is no replacement edge in the patch. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace Fixed.Meter
open TieBookWrapper (Row)
open SymbolicApply (TaggedPointRow)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (optPtr ifEq ifEq_true ifEq_false)
variable {s t u : Splitter.Mem} {line : Line} {a b : Loc} {data : Data} {sd : Bool}
  {x y : Bool} {k : Cut} {vs : List Loc}

open DCH.Unified.JoinDelete (repeatWhileNeq whileNeq_step whileNeq_done)
variable {hi : Loc} {pre post : List Loc} {east : Bool}

def loop (east : Bool) := repeatWhileNeq 23 18 31 (body east)

def Outcome (data : Data) (sd : Bool) (line : Line) (east : Bool) (rows : List Loc)
    (h g : Heap) :=
  (g = h ∧ ∀ a b, pair rows a b → Safe data sd line east a b ≠ true) ∨
  ∃ a b, pair rows a b ∧ Safe data sd line east a b = true ∧
    g = h.insert line.addr (lineRow (DisjointCoreTwoPhase.Scan.record line a (some b) none))

theorem Outcome.extend {h g : Heap}
    (fail : Safe data sd line east a b ≠ true) (prev : Outcome data sd line east (b::vs) h g) :
    Outcome data sd line east (a::b::vs) h g := by
  rcases prev with ⟨eq,stop⟩|⟨l,r,⟨p,q,e⟩,ok,eq⟩
  · refine Or.inl ⟨eq,?_⟩
    rintro l r ⟨pre,post,path⟩
    cases pre with
    | nil =>
      simp at path
      obtain ⟨rfl,rfl,rfl⟩ := path
      exact fail
    | cons c rest =>
      exact stop l r ⟨rest,post,(List.cons.inj path).2⟩
  exact Or.inr ⟨l,r,⟨a::p,q,congrArg (a :: ·) e⟩,ok,eq⟩

theorem loop_runs (east : Bool) (pos : Position s line a hi) (pin : PinnedLane data s.heap sd)
    (cut : data.lane sd = pre ++ a :: (vs ++ post))
    (last : (a::vs).getLast? = some hi) (unique : ((data.lane sd).map Loc.addr).Nodup)
    (plain : ∀ v ∈ a::vs, ¬scalarTag s.heap v.addr)
    (links : ∀ v ∈ a::vs, ∃ row, s.heap.lookup v.cache = some row ∧ row 6 = .ptr v.addr) :
    ∃ t, (loop east).Runs s t ((bodyFee east + 2)*vs.length+1) s.size ∧
      Keep s t ∧ Outcome data sd line east (a::vs) s.heap t.heap := by
  induction vs generalizing s a pre with
  | nil =>
    obtain rfl : a = hi := by simpa using last
    have stop := pos.cur.trans pos.stop.symm
    refine ⟨s,(whileNeq_done stop).mono (by simp) le_rfl,fun _ _ _ => rfl,
      Or.inl ⟨rfl,?_⟩⟩
    rintro l r ⟨p,q,e⟩
    have n := congrArg List.length e
    simp at n
    omega
  | cons b vs ih =>
    rw [List.getLast?_cons_cons] at last
    have ne : s.reg 23 ≠ s.reg 18 := by
      rw [pos.cur,pos.stop]
      intro bad
      have mem := List.mem_of_getLast? last
      obtain ⟨_,ca,pa⟩ := links a (by simp)
      obtain ⟨_,ch,ph⟩ := links hi (List.mem_cons_of_mem _ mem)
      rw [Word.ptr.inj bad] at ca
      obtain rfl := Option.some.inj (ca.symm.trans ch)
      have eq := Word.ptr.inj (pa.symm.trans ph)
      have nd := unique
      rw [cut,List.map_append,List.map_cons] at nd
      have off := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
      exact off (eq.symm ▸ List.mem_map_of_mem (f:=Loc.addr) (List.mem_append_left post mem))
    obtain ⟨u,go,k,act⟩ := body_runs east pos pin (b:=b) (post:=vs++post) cut
      (plain a (by simp)) (plain b (by simp)) (links a (by simp))
    rcases act with ⟨ok,heap,stop⟩|⟨fail,heap,next⟩
    · have size := go.output_size
      exact ⟨u,(whileNeq_step ne go (whileNeq_done stop)).mono
        (by rw [List.length_cons,Nat.mul_succ];omega) (by omega),k,
        Or.inr ⟨a,b,⟨[],vs,rfl⟩,ok,heap⟩⟩
    obtain ⟨t,run,keep,res⟩ := ih next (by rw [heap];exact pin)
      (pre:=pre++[a]) (by simpa using cut) last (by
        rw [heap];exact fun v m => plain v (List.mem_cons_of_mem _ m)) (by
        rw [heap];exact fun v m => links v (List.mem_cons_of_mem _ m))
    rw [heap] at res
    exact ⟨t,(whileNeq_step ne go run).mono (by rw [List.length_cons,Nat.mul_succ];omega)
      (by simp [Store.size,heap]),k.trans keep,res.extend fail⟩
end Fixed.Meter
end DCH.Unified.Merger.PhysMergerFinal.Start
