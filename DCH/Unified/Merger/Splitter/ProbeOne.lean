module
public import DCH.Unified.Merger.Splitter.ProbeControl
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical
open OracleArray.ProbeTree ProtectedSearch
namespace Scalar

open Replay

def source (k : ℕ) : Option NumList → NumList
  | none => powers (k+1)
  | some _ => []

def flags : Option NumList → NumList
  | none => []
  | some xs => xs

def owed (k : ℕ) : Option NumList → ℕ
  | none => 26*(k+1)
  | some _ => 0

theorem powerLength (k : ℕ) : (powers k).length = k := by
  induction k <;> simp_all [powers]

theorem unpackLength (xs : NumList) (n h : ℕ) (acc : NumList) :
    (unpack xs n h acc).1.length = xs.length+acc.length := by
  induction xs generalizing n h acc with
  | nil => simp [unpack]
  | cons p xs ih =>
    rw [unpack]
    split <;> simp only [ih,List.length_cons] <;> omega

def width := ops [.sub 11 10 17,.add 17 1 17,.set 18 0]
def prepareStack : Code := Routine.branch (.equal 24 26) (.skip 32 10)
  (Routine.seq 26 width.code unpackLoop)
def restore : Code := Routine.branch (.equal (port 23) (port 0)) (.skip 32 10)
  ((push false 19).toRoutine 26)
def narrowCode (r b : Idx) : Code :=
  Routine.seq 26 prepareStack <| Routine.seq 26 ((pop false 19).toRoutine 26) <|
    Routine.seq 26 (bisect r b).code restore
def oneCode (r b : Idx) : Code :=
  Routine.branch (.equal (port 12) (port 0)) (narrowCode r b) (grow r b).code

variable {n k : ℕ} {c : ProtectedColoring n} {v u : Regs} {f : Option NumList}

theorem simSkip (v : Regs) (xs ys : NumList) : Sim (.skip 32 10) v v xs ys xs ys 0 := by
  intro s g h
  exact ⟨_,Routine.skip_runs _,h⟩

theorem prepare_sim {l h : ℕ} (pos : AtCursor v (.narrow l h)) (one : v 1 = 1)
    (valid : Stack (.narrow l h) f) (k : ℕ) :
    let xs := match f with
      | none => (unpack (powers (k+1)) (h-l+1) 0 []).1
      | some ys => ys
    ∃ a q tail, Sim prepareStack v a (source k f) (flags f) [] (q::tail) (owed k f+10) ∧
      Same 17 v a ∧ xs = q::tail := by
  cases f with
  | some ys =>
    cases ys with
    | nil =>
      obtain ⟨_,code,le,_⟩ := valid
      cases code
      omega
    | cons q tail =>
      refine ⟨v,q,tail,?_,fun _ _ => rfl,rfl⟩
      unfold prepareStack
      apply Sim.weaken (w:=0+1) _ (by simp [owed])
      apply Sim.branch (flag:=true) (w:=0)
      · intro s g a
        have eq : s.reg 24 = s.reg 26 :=
          (pile_test true (xs:=[]) (ys:=q::tail) a).mpr rfl
        simp [Comparison.target,eq]
      exact simSkip ..
  | none =>
    let a := width.eval v
    have saved : Same 17 v a := by
      intro i hi
      simp [a,width,ops,Block.eval,Function.update_of_ne (show i ≠ 17 by intro e;subst i;contradiction),
        Function.update_of_ne (show i ≠ 18 by intro e;subst i;contradiction)]
    obtain ⟨b,run,keep⟩ := unpack_sim a (powers (k+1)) [] ((saved 1 (by decide)).trans one)
    have w : a 17 = h-l+1 := by simp +decide [a,width,ops,Block.eval,pos.1,pos.2.1,one]
    have z : a 18 = 0 := by simp +decide [a,width,ops,Block.eval]
    have len := unpackLength (powers (k+1)) (h-l+1) 0 []
    rw [powerLength] at len
    rw [w,z] at run
    cases eq : (unpack (powers (k+1)) (h-l+1) 0 []).1 with
    | nil => rw [eq] at len;simp at len
    | cons q tail =>
      rw [eq] at run
      refine ⟨b,q,tail,?_,saved.trans keep,rfl⟩
      unfold prepareStack
      apply Sim.weaken (w:=width.cost+1+(26*(powers (k+1)).length+1)+1) _
        (by rw [powerLength];change 7+1+(26*(k+1)+1)+1 ≤ 26*(k+1)+10;omega)
      apply Sim.branch (flag:=false)
      · intro s g enc
        have ne : s.reg 24 ≠ s.reg 26 :=
          (pile_test true (xs:=powers (k+1)) (ys:=[]) enc).not.mpr (by simp [powers])
        simp [Comparison.target,ne]
      exact (width.sound _).seq run

theorem restore_sim (v : Regs) (zero : v 0 = 0) (xs : NumList) :
    Sim restore v v [] xs [] (if v 23 = 0 then xs else v 19::xs) 8 := by
  unfold restore
  split <;> rename_i e
  · exact Sim.branch (flag:=true) (fun a => by simp [Comparison.target,a.num,e,zero])
      ((simSkip ..).weaken (by decide : 0 ≤ 7))
  · exact Sim.branch (flag:=false) (fun a => by simp [Comparison.target,a.num,e,zero])
      (push_sound false 19 v xs [])

theorem one_sim {s : Cursor} {r b : Idx} (col : readColor c v r b)
    (hr : r.val < 8) (hb : b.val < 8) (zero : v 0 = 0) (unit : v 1 = 1)
    (cur : AtCursor v s) (legal : Legal c s) (valid : Stack s f) (k : ℕ) :
    let out := one c.inspect (powers (k+1)) f s
    ∃ u w, Sim (oneCode r b) v u (source k f) (flags f) (source k out.2.1) (flags out.2.1) w ∧
      Same 10 v u ∧ After v u s out.1 ∧ w + owed k out.2.1 ≤ owed k f + 100 := by
  cases s with
  | grow l h z =>
    cases f with
    | some => exact False.elim valid
    | none =>
      have result := grow_correct col hr hb unit cur
      refine ⟨_,(grow r b).cost+1,?_,result.1.1,result.2,?_⟩
      · unfold oneCode
        apply Sim.branch (flag:=false)
        · intro a g enc
          have ne : v 12 ≠ v 0 := by rw [cur.2.2,zero];exact Nat.ne_of_gt legal.2
          simp [Comparison.target,enc.num,ne]
        exact (grow r b).sound _
      · change (grow r b).cost+1+owed k none ≤ owed k none+100
        have : (grow r b).cost ≤ 90 := by
          simp [grow,firstIndex,secondIndex,inspectAt,foundAt,ops,middle,rightEdge,leftEdge,
            suspend,Block.cost]
        omega
  | narrow l h =>
    obtain ⟨a,q,tail,prep,same,eq⟩ := prepare_sim cur unit valid k
    let m := Function.update a (19 : Idx) q
    have prev : Same 17 v m := by
      intro j hj
      simp [m,Function.update_of_ne (show j ≠ 19 by intro e;subst j;contradiction),same j hj]
    have c' : readColor c m r b :=
      ⟨(prev r (by omega)).trans col.1,(prev b (by omega)).trans col.2⟩
    have cur' : AtCursor m (.narrow l h) :=
      ⟨(prev 10 (by decide)).trans cur.1,(prev 11 (by decide)).trans cur.2.1,
       (prev 12 (by decide)).trans cur.2.2⟩
    let u := (bisect r b).eval m
    obtain ⟨stable,after,fs⟩ := bisect_correct (tail:=tail) c' hr hb
      ((prev 1 (by decide)).trans unit) cur'
    have mq : m 19 = q := by simp [m]
    have uq : u 19 = q := stable.2.trans mq
    rw [mq] at after fs
    have keep : Same 10 v u := fun j hj => (stable.1 _ hj).trans (prev _ (by omega))
    have end_ := restore_sim u ((keep 0 (by decide)).trans zero) tail
    rw [uq] at end_
    have run := prep.seq ((pop_sound false 19 a q tail []).seq (((bisect r b).sound m).seq end_))
    have exact_ : (one c.inspect (powers (k+1)) f (.narrow l h)).1 =
          (Replay.narrow c.inspect l h (q::tail)).1 ∧
        (one c.inspect (powers (k+1)) f (.narrow l h)).2.1 =
          some (if u 23 = 0 then tail else q::tail) := by
      cases f <;> simp only [one] at eq ⊢ <;> rw [eq] <;> exact ⟨rfl,fs⟩
    dsimp only
    rw [exact_.1,exact_.2]
    refine ⟨u,owed k f+10+1+(7+1+((bisect r b).cost+1+8))+1,?_,keep,?_,?_⟩
    · unfold oneCode
      apply Sim.branch (flag:=true)
      · intro t g enc
        simp [Comparison.target,enc.num,cur.2.2,zero]
      exact run
    · cases e : Replay.narrow c.inspect l h (q::tail) with
      | mk choice opt =>
        rw [e] at after
        cases choice <;> simpa only [After,prev 14 (by decide),prev 13 (by decide)] using after
    · have : (bisect r b).cost ≤ 60 := by
        simp [bisect,midIndex,inspectAt,foundAt,ops,rightEdge,leftEdge,suspend,Block.cost]
      rw [owed];omega

end Scalar
end DCH.Unified.Merger.Splitter
