module

public import DCH.Queries.Machine.Issue
import Mathlib.Tactic

/-! A finite public query controller can branch on scalar comparisons,
perform chart calls, and return original algebraic point coordinates.
Its cost includes every marshaling operation and every control transfer.
Its own workspace uses registers only, even across the chart calls. -/

@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.Workspace
open PointerMachine

inductive Relation | equal | less

def Relation.test (cmp : Relation) (a b : ℝ) := match cmp with
  | .equal => decide (a=b)
  | .less => decide (a<b)

def Relation.cmp (r : Relation) (x y : Fin R) : Comparison R := match r with
  | .equal => .equal x y
  | .less => .less x y

inductive Plan (B : ℕ)
  | finish (ans : Reply (B+B))
  | test (cmp : Relation) (a b : Scalar (B+B)) (yes no : Plan B)
  | query (mode : Search) (k : Frame) (mirror : Bool) (a b : Scalar (B+B)) (dst : Fin B) (miss hit : Plan B)

namespace Plan

abbrev Env (B : ℕ) := Fin (B+B) → ℝ

inductive Evaluation (S : Finset Point) : Plan B → Env B → Answer → Prop
  | finish (v) (ans) : Evaluation S (.finish ans) v (ans.value v)
  | yes {cmp a b t f v ans} (decide_ : cmp.test (a.eval v) (b.eval v)=true) (run : Evaluation S t v ans) :
      Evaluation S (.test cmp a b t f) v ans
  | no {cmp a b t f v ans} (decide_ : cmp.test (a.eval v) (b.eval v)=false) (run : Evaluation S f v ans) :
      Evaluation S (.test cmp a b t f) v ans
  | miss {mode k rev a b dst f t v ans} (answer : mode.valid k rev S (a.eval v) (b.eval v) none)
      (run : Evaluation S f v ans) : Evaluation S (.query mode k rev a b dst f t) v ans
  | hit {mode k rev a b dst f t v p ans} (answer : mode.valid k rev S (a.eval v) (b.eval v) (some p))
      (run : Evaluation S t (setPair v dst p) ans) : Evaluation S (.query mode k rev a b dst f t) v ans

def compile (C : Kernel K F) (T : ℕ) : Plan B → Routine (Registers K (B+B) T) F
  | .finish a => publish K T F a.fields
  | .test cmp a b yes no =>
    Routine.seq (io 0) (args K T F a b)
      (Routine.branch (cmp.cmp (io 1) (io 2)) (yes.compile C T) (no.compile C T))
  | .query mode k rev a b dst miss hit =>
    Routine.seq (io 0) (issue C T mode k rev a b)
      (Routine.seq (io 0) ((Assignment.clear (io 8)).routine F)
        (Routine.branch (.equal (io 0) (io 8)) (miss.compile C T)
          (Routine.seq (io 0) (capture K T F dst) (hit.compile C T))))

def fieldNeed : List (Field V) → ℕ
  | [] => 0
  | z::zs => max z.2.cells (fieldNeed zs)

theorem fieldNeed_le {zs : List (Field V)} {z : Field V} (mem : z ∈ zs) : z.2.cells ≤ fieldNeed zs := by
  induction zs with
  | nil => simp at mem
  | cons y ys ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact le_max_left ..
    · exact (ih tail).trans (le_max_right ..)

def need : Plan B → ℕ
  | .finish r => fieldNeed r.fields
  | .test _ a b t f | .query _ _ _ a b _ t f => max (max a.cells b.cells) (max t.need f.need)

def work (time : ℕ) : Plan B → ℕ
  | .finish r => fieldTime r.fields
  | .test _ a b t f => 2*(a.cells+b.cells)+7+max (t.work time) (f.work time)
  | .query _ _ _ a b _ t f => time+2*(a.cells+b.cells)+26+max (t.work time) (f.work time)

/-- The uniform constant depends only on the compiled query text. -/
theorem work_linear (p : Plan B) (n : ℕ) : p.work n ≤ p.work 1*(n+1) := by
  induction p with
  | finish r => exact Nat.le_mul_of_pos_right _ (by omega)
  | test cmp a b t f it jf | query mode k rev a b dst t f it jf =>
    have sub := max_le_max it jf
    rw [←max_mul] at sub
    simp only [work,Nat.add_mul]
    nlinarith [Nat.le_mul_of_pos_right (2*(a.cells+b.cells)+7) (show 0<n+1 by omega),
      Nat.zero_le ((2*(a.cells+b.cells))*n)]

private theorem cmp_target {s : Mem K V T F} (cmp : Relation) {a b : ℝ} (arg : Argument s.base (a,b)) :
    (cmp.cmp (io 1) (io 2)).target s=some (cmp.test a b) := by
  have x : s.reg (io 1)=.scalar a := arg.1
  have y : s.reg (io 2)=.scalar b := arg.2
  cases cmp <;> simp [Relation.cmp,Comparison.target,Relation.test,x,y]

private theorem clearFlag (s : Mem K V T F) (v : Fin V → ℝ) (typed : Typed s v) (a : Option Point) (reply : PointReply s.base a) :
    let u := s.put (io 8) .nil
    saved u.base=saved s.base ∧ PointReply u.base a ∧ Typed u v ∧ u.reg (io 8)=.nil := by
  let u := s.put (io 8) .nil
  have beq : u.base=s.base.put (port 8) .nil := by
    simp only [u,Store.put,Store.base,Store.mk.injEq,and_true]
    funext i
    by_cases eq : i=port 8
    · subst i; simp [io,baseReg]
    · have ne : Fin.castAdd (V+(T+1)) i ≠ io (K:=K) 8 := fun e => eq (Fin.castAdd_inj.mp e)
      simp [Function.update_of_ne eq,Function.update_of_ne ne]
  change saved u.base=saved s.base ∧ PointReply u.base a ∧ Typed u v ∧ _
  rw [beq]
  refine ⟨?_,?_,?_,by simp [Store.put]⟩
  · simp only [Store.put,saved,Store.mk.injEq,and_true]
    funext j
    have ne : Fin.natAdd 9 j ≠ port (K:=K) 8 := fun e => by have := congrArg Fin.val e; simp [port] at this; omega
    simp [Store.extra,Function.update_of_ne ne]
  · cases a <;> simpa [PointReply,Argument,Pair,Store.put,Store.base,port,Function.update] using reply
  · intro i
    have ne : slot (K:=K) (T:=T) i ≠ io 8 := (leftSlot (port 8) i).symm
    simpa [u,Store.put,Function.update_of_ne ne] using typed i

theorem compiled (p : Plan B) (C : Kernel K F) {I S time space}
    (vertical : VerticalSpec C I S time space) (contact : ContactSpec C I S time space)
    (v : Env B) {s : Mem K (B+B) T F} (typed : Typed s v) (rep : I (saved s.base)) (fits : p.need≤T+1) :
    ∃ u ans, (p.compile C T).Runs s u (p.work time) (max s.size space) ∧
      I (saved u.base) ∧ Output u.base ans ∧ Evaluation S p v ans := by
  induction p generalizing v s with
  | finish r =>
    obtain ⟨u,run,final⟩ := publish_runs r.fields v typed (fun z hz => (fieldNeed_le hz).trans fits)
    exact ⟨_,_,run.mono le_rfl (le_max_left ..),by rwa [final,storeFields_saved],final ▸ r.fields_correct v s.base,.finish ..⟩
  | test cmp a b t f yes no =>
    simp only [need,max_le_iff] at fits
    obtain ⟨m,prepare,held,arg,mv⟩ := args_runs a b v typed fits.1.1 fits.1.2
    have valid : I (saved m.base) := held ▸ rep
    have size : m.size=s.size := saved_size held
    have h := cmp_target cmp arg
    cases dec : cmp.test (a.eval v) (b.eval v) with
    | true =>
      obtain ⟨u,ans,run,pres,out,exec⟩ := yes v mv valid fits.2.1
      rw [dec] at h
      exact ⟨u,ans,(Routine.seq_runs (io 0) prepare (Routine.branch_runs h run)).mono (by simp only [work]; omega) (by omega),
        pres,out,.yes dec exec⟩
    | false =>
      obtain ⟨u,ans,run,pres,out,exec⟩ := no v mv valid fits.2.2
      rw [dec] at h
      exact ⟨u,ans,(Routine.seq_runs (io 0) prepare (Routine.branch_runs h run)).mono (by simp only [work]; omega) (by omega),
        pres,out,.no dec exec⟩
  | query mode k rev a b dst f t miss hit =>
    simp only [need,max_le_iff] at fits
    obtain ⟨m,answer,ask,valid,r,mv,result⟩ := issue_runs mode C vertical contact k rev a b v typed rep fits.1.1 fits.1.2
    let z := m.put (io 8) .nil
    have clear : ((Assignment.clear (io 8)).routine F).Runs m z 1 m.size := Assignment.runs rfl
    obtain ⟨held,reply,zv,flag⟩ := clearFlag m v mv answer r
    have hp : I (saved z.base) := held ▸ valid
    have bound := ask.output_size
    have sz : z.size=m.size := rfl
    have more : (m.put (io 8) .nil).size=m.size := rfl
    cases answer with
    | none =>
      have tag : z.reg (io 0)=.nil := reply
      have cmp : (Comparison.equal (io 0) (io 8)).target z=some true := by simp [Comparison.target,tag,flag,z]
      obtain ⟨u,ans,run,pres,out,exec⟩ := miss v zv hp fits.2.1
      refine ⟨u,ans,(Routine.seq_runs (io 0) ask (Routine.seq_runs (io 0) clear (Routine.branch_runs cmp run))).mono ?_ ?_,
        pres,out,.miss result exec⟩
      · simp only [work]; omega
      · omega
    | some p =>
      obtain ⟨tag,arg⟩ := reply
      change z.reg (io 0)=.scalar 0 at tag
      have cmp : (Comparison.equal (io 0) (io 8)).target z=some false := by simp [Comparison.target,tag,flag,z]
      obtain ⟨m',cp,beq,nv⟩ := capture_runs dst v zv arg
      obtain ⟨u,ans,run,pres,out,exec⟩ := hit _ nv (by rwa [beq]) fits.2.2
      have size : m'.size=z.size := congrArg (fun w : Memory K F => w.heap.keys.card) beq
      refine ⟨u,ans,(Routine.seq_runs (io 0) ask (Routine.seq_runs (io 0) clear (Routine.branch_runs cmp
        (Routine.seq_runs (io 0) cp run)))).mono ?_ ?_,pres,out,.hit result exec⟩
      · simp only [work]; omega
      · omega

end Plan
end DCH.Primal.Physical.Workspace
