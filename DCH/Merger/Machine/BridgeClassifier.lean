module

public import DCH.Merger.Machine.BridgeGeometry

/-! The geometric branch of FindBridge, compiled as one finite routine.
It preserves the source cursors, bounds and bypass directory registers. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open PointerMachine

abbrev R := 192
abbrev F := 9
abbrev Mem := PointerMachine.Store R F
abbrev Code := Script R F
abbrev Reg := Fin R

def valueReg (i : Fin 13) : Reg := ⟨40+i.val,by change 40+i.val<192;omega⟩
def tmp (i : ℕ) : Reg := ⟨64+i%128,by change 64+i%128<192;omega⟩
def Typed (s : Mem) (v : Fin 13→ℝ) := ∀ i,s.reg (valueReg i)=.scalar (v i)
def Held (s t : Mem) := t.heap=s.heap ∧ ∀ i : Reg,i.val<40→i≠18→t.reg i=s.reg i

def action : BridgeMove→ℝ
  | .found => 0 | .leftPrev => 1 | .leftNext => 2 | .rightPrev => 3 | .rightNext => 4

inductive Rules where
  | out (m : BridgeMove)
  | test (e : Scalar) (yes no : Rules)

def Rules.eval (v : Fin 13→ℝ) : Rules→BridgeMove
  | .out m => m
  | .test e yes no => if 0<e.eval v then yes.eval v else no.eval v

def Rules.small : Rules→Prop
  | .out _ => True
  | .test e y n => e.cells≤128 ∧ y.small ∧ n.small

def classifier : Rules :=
  .test (cross px qx lp) (.out .leftPrev) <|
  .test (cross px qx rn) (.out .rightNext) <|
  .test (cross px qx ln)
    (.test (cross px qx rp) (.test heights (.out .rightPrev) (.out .leftNext)) (.out .leftNext))
    (.test (cross px qx rp) (.out .rightPrev) (.out .found))

theorem classifier_small : classifier.small := by simp only [classifier,Rules.small];decide

theorem classifier_correct {S T : Finset Point} {A B : Neighbors}
    (a : A.Valid S) (b : B.Valid T) (lr : A.point.1<B.point.1) (z : ℝ) :
    classifier.eval (values A B z)=direction A B z := by
  obtain ⟨u,v,w,x⟩ := geometry_tests a b lr z
  have rel {P : Prop} [Decidable P] {w : Bool} (h : decide P=w) : (P ↔ w=true) := by rw [←h,decide_eq_true_eq]
  simp only [classifier,Rules.eval,direction,rel u,rel v,rel w,rel x]
  by_cases h₁ : A.aboveLeft (edgeSlope A.point B.point)=true
  · simp only [h₁,ite_true]
  simp [h₁]
  by_cases h₂ : B.belowRight (edgeSlope A.point B.point)=true
  · simp only [h₂,ite_true]
  simp [h₂]
  by_cases h₃ : A.belowRight (edgeSlope A.point B.point)=true
  · simp only [h₃,ite_true]
    by_cases h₄ : B.aboveLeft (edgeSlope A.point B.point)=true
    · simp only [h₄,ite_true]
      cases ha : A.next with
      | none => simp [Neighbors.belowRight,ha] at h₃
      | some nxt =>
        cases hb : B.prev with
        | none => simp [Neighbors.aboveLeft,hb] at h₄
        | some prv =>
          have bound := height_test a b ha hb z
          by_cases h : heights.eval (values A B z)≤0
          · simp [not_lt_of_ge h,bound.mp h]
          · simp [lt_of_not_ge h,lt_of_not_ge (fun e => h (bound.mpr e))]
    · simp [h₄]
  · simp [h₃]

def assignments (as : List (Assignment R)) : Code := ops (as.map Atom.assignment)

theorem assignments_exec (as : List (Assignment R)) (s : Mem) :
    (assignments as).exec s=Assignment.execute s as := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    change (a.eval s).bind _=_
    cases e : a.eval s with
    | none => simp [e,Assignment.execute]
    | some t => simpa [e,Assignment.execute,assignments] using ih t

theorem assign_heap {s t : Mem} {as : List (Assignment R)} (run : Assignment.execute s as=some t) : t.heap=s.heap :=
  (Assignment.sequence_runs 0 _ run).2

def Rules.script : Rules→Code
  | .out m => set 18 (action m)
  | .test e y n => .seq (assignments (e.ops valueReg tmp 0)) (.branch (.less 19 (tmp 0)) y.script n.script)

theorem Rules.run (q : Rules) (small : q.small) (v : Fin 13→ℝ) (s : Mem) (cert : Typed s v)
    (zero : s.reg 19=.scalar 0) : ∃ t,q.script.exec s=some t ∧ Held s t ∧ t.reg 18=.scalar (action (q.eval v)) := by
  induction q generalizing s with
  | out m =>
    let t := s.put 18 (.scalar (action m))
    exact ⟨t,rfl,⟨rfl,fun i _ h => Function.update_of_ne h ..⟩,by simp [t,Store.put,eval]⟩
  | test e y n iy in_ =>
    have ⟨sz,ys,ns⟩ := small
    have ⟨m,walk,value,kept⟩ := e.execute valueReg tmp 0 v s cert
      (fun x i _ _ eq => by have h := congrArg Fin.val eq;change 40+x.val=64+i%128 at h;omega)
      (fun i j _ ai _ aj eq => by have h := congrArg Fin.val eq
                                  change 64+i%128=64+j%128 at h
                                  rw [Nat.zero_add] at ai aj
                                  simpa [Nat.mod_eq_of_lt (ai.trans_le sz),Nat.mod_eq_of_lt (aj.trans_le sz)] using h)
    have heap := assign_heap walk
    have low (r : Reg) (h : r.val<64) : m.reg r=s.reg r := kept _ (fun i _ _ eq => by
      have ht := congrArg Fin.val eq;change r.val=64+i%128 at ht;omega)
    have typed : Typed m v := fun i => (low _ (by change 40+i.val<64;omega)).trans (cert _)
    have z := (low 19 (by decide)).trans zero
    have first : (assignments (e.ops valueReg tmp 0)).exec s=some m := (assignments_exec ..).trans walk
    have comb {t : Mem} (h : Held m t) : Held s t := ⟨h.1.trans heap,fun i hi ne => (h.2 _ hi ne).trans (low i (by omega))⟩
    by_cases hit : 0<e.eval v
    · obtain ⟨t,w,keep,ret⟩ := iy ys m typed z
      exact ⟨t,by simp [script,Script.exec,first,Comparison.target,z,value,hit,w],comb keep,by simpa only [eval,hit,ite_true] using ret⟩
    · obtain ⟨t,w,keep,ret⟩ := in_ ns m typed z
      exact ⟨t,by simp [script,Script.exec,first,Comparison.target,z,value,hit,w],comb keep,by simpa only [eval,hit,ite_false] using ret⟩

theorem classify {S T : Finset Point} {A B : Neighbors} (a : A.Valid S) (b : B.Valid T)
    (lr : A.point.1<B.point.1) (z : ℝ) (s : Mem) (data : Typed s (values A B z)) (zero : s.reg 19=.scalar 0) :
    ∃ t,(classifier.script.code 0).Runs s t classifier.script.cost s.size ∧ Held s t ∧ t.reg 18=.scalar (action (direction A B z)) := by
  obtain ⟨t,run,h,ans⟩ := classifier.run classifier_small _ s data zero
  exact ⟨t,(classifier.script.sound 0 run).1,h,by rwa [classifier_correct a b lr] at ans⟩

end DCH.Merger.Physical.BridgeCode
