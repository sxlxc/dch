module
public import DCH.Unified.Merger.Splitter.ProbePair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter
open PointerMachine FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut
open scoped Classical

open OracleArray.ProbeTree

namespace Scan

/-- Resident decision rows. Fields 0 and 1 are genuine item pointers
(or the two sentinels), 2 and 3 are branches, and 4 is the resume link.
Both comparisons of an expansion resume at its first pair. -/
structure Cell (h : Rows) (valid : Word → Prop) (pc : Word) (pair : Word × Word)
    (left right resumeAt : Word) : Prop where
  stored : ∃ a r, pc = .ptr a ∧ h.lookup a = some r ∧
    r 0 = pair.1 ∧ r 1 = pair.2 ∧ r 2 = left ∧ r 3 = right ∧ r 4 = resumeAt
  low : valid pair.1
  high : valid pair.2

inductive Linked (h : Rows) (valid : Word → Prop) : Word → Node Word → Prop
  | empty : Linked h valid .nil .empty
  | turn {p pair l r a b}
      (row : Cell h valid p pair a b p)
      (left : Linked h valid a l) (right : Linked h valid b r) :
      Linked h valid p (.turn pair l r)
  | expand {p q low high l m r a b c}
      (first : Cell h valid p low a q p) (second : Cell h valid q high b c p)
      (left : Linked h valid a l) (center : Linked h valid b m) (right : Linked h valid c r) :
      Linked h valid p (.expand low high l m r)

inductive Path (h : Rows) (valid : Word → Prop) (test : Word → Bool × Bool) :
    Word → OracleArray.ProbeTree.Answer Word → ℕ → Prop
  | hit {p pair l r b x} (row : Cell h valid p pair l r b) (seen : testPair test pair = .found x) :
      Path h valid test p (.found x) 1
  | pause {p pair l r b node} (row : Cell h valid p pair l r b)
      (seen : testPair test pair = .pause) (save : Linked h valid b node) :
      Path h valid test p (.pause node) 1
  | left {p pair l r b out k} (row : Cell h valid p pair l r b)
      (seen : testPair test pair = .left) (tail : Path h valid test l out k) :
      Path h valid test p out (k+1)
  | right {p pair l r b out k} (row : Cell h valid p pair l r b)
      (seen : testPair test pair = .right) (tail : Path h valid test r out k) :
      Path h valid test p out (k+1)

variable {h : Rows} {valid : Word → Prop} {test : Word → Bool × Bool} {p : Word}

theorem linked_path {node : Node Word} (a : Linked h valid p node)
    (ok : (walk test node).1 ≠ .invalid) :
    ∃ k, Path h valid test p (walk test node).1 k ∧ k ≤ 2*(walk test node).2 := by
  induction a with
  | empty => exact (ok rfl).elim
  | @turn p pair l r x y row left right il ir =>
    rw [walk] at ok ⊢
    cases seen : testPair test pair <;> rw [seen] at ok
    · exact ⟨1,.hit row seen,by norm_num⟩
    · exact ⟨1,.pause row seen (.turn row left right),by norm_num⟩
    · obtain ⟨k,path,bound⟩ := il ok
      exact ⟨_,.left row seen path,by dsimp only [advance];omega⟩
    · obtain ⟨k,path,bound⟩ := ir ok
      exact ⟨_,.right row seen path,by dsimp only [advance];omega⟩
  | @expand p q low high l m r x y z first second left mid right il im ir =>
    rw [walk] at ok ⊢
    cases seen : testPair test low <;> rw [seen] at ok
    · exact ⟨1,.hit first seen,by norm_num⟩
    · exact ⟨1,.pause first seen (.expand first second left mid right),by norm_num⟩
    · obtain ⟨k,path,bound⟩ := il ok
      exact ⟨_,.left first seen path,by dsimp only [advance];omega⟩
    · dsimp only at ok ⊢
      cases seen' : testPair test high <;> rw [seen'] at ok
      · exact ⟨2,.right first seen (.hit second seen'),by norm_num⟩
      · exact ⟨2,.right first seen (.pause second seen' (.expand first second left mid right)),by norm_num⟩
      · obtain ⟨k,path,bound⟩ := im ok
        exact ⟨_,.right first seen (.left second seen' path),by dsimp only [advance];omega⟩
      · obtain ⟨k,path,bound⟩ := ir ok
        exact ⟨_,.right first seen (.right second seen' path),by dsimp only [advance];omega⟩

def Direct (h : Rows) (valid : Word → Prop) (g : Rows) (p x : Word) :=
  g = h ∧ p = x ∧ valid x

def fetch : Micro := .seqList [.read 24 0 25,.read 24 1 30,.clear 31,.read 24 4 26]
def jump : Micro := .ifEq 29 27 (.clear 24)
  (.ifEq 29 20 (.read 24 3 24) (.read 24 2 24))

def round (color : Code) := Routine.seq 27 (fetch.toRoutine 27)
  (Routine.seq 27 (probeStepRoutine color) (jump.toRoutine 27))

def scanRoutine (color : Code) := repeatWhileNeq 24 27 27 (round color)

def Result (h : Rows) (valid : Word → Prop) (s : Mem) : OracleArray.ProbeTree.Answer Word → Prop
  | .found x => s.reg 21 = x
  | .pause node => s.reg 21 = .nil ∧ Linked h valid (s.reg 26) node
  | .invalid => False

def Change (s : Mem) (l r b : Word) : Decision Word → Prop
  | .found x => s.reg 24 = .nil ∧ s.reg 21 = x
  | .pause => s.reg 24 = .nil ∧ s.reg 21 = .nil ∧ s.reg 26 = b
  | .left => s.reg 24 = l
  | .right => s.reg 24 = r

theorem round_runs {color : Code} {cost : ℕ} {s : Mem} {pair : Word × Word} {l r b : Word}
    (oracle : ReadsColor (Direct h valid) color test cost) (row : Cell h valid p pair l r b)
    (heap : s.heap = h) (pc : s.reg 24 = p) (nil : s.reg 27 = .nil) :
    ∃ t, (round color).Runs s t (2*cost+32) s.size ∧ t.heap = h ∧ t.reg 27 = .nil ∧ t.reg 28 = s.reg 28 ∧
      Change t l r b (testPair test pair) := by
  obtain ⟨a,z,hp,lk,x,y,left,right,back⟩ := row.stored
  let u := (((s.put 25 pair.1).put 30 pair.2).put 31 .nil).put 26 b
  have ex : fetch.exec s = some u := by
    simp +decide [fetch,Step.seqList,Step.exec,pc,hp,heap,lk,x,y,back,u,Store.put]
  have first : (fetch.toRoutine 27).Runs s u 7 s.size := (Step.sound _ _ ex).1
  have uh : u.heap = h := heap
  obtain ⟨v,pr,same,tag,res⟩ := probeStepRoutine_runs (s:=u) (x:=pair.1) (y:=pair.2) oracle
    ⟨uh,by simp +decide [u,Store.put],row.low⟩ ⟨uh,by simp +decide [u,Store.put,other],row.high⟩
    (by simp +decide [u,Store.put,nil])
  have vp : v.reg 24 = .ptr a := by rw [same.2 24 (by decide)];simp +decide [u,Store.put,pc,hp]
  have vn : v.reg 27 = .nil := by rw [same.2 27 (by decide)];simp +decide [u,Store.put,nil]
  have vb : v.reg 26 = b := by rw [same.2 26 (by decide)];simp [u,Store.put]
  have vh := same.1.trans uh
  have dest : ∃ d, jump.exec v = some (v.put 24 d) ∧ Change (v.put 24 d) l r b (testPair test pair) := by
    cases e : testPair test pair <;> rw [e] at res
    · exact ⟨.nil,by simp [jump,Step.exec,res.1,vn],by simp +decide [Change,Store.put,res.2.2.1]⟩
    · exact ⟨.nil,by simp [jump,Step.exec,res.1,vn],by simp +decide [Change,Store.put,res.2,vb]⟩
    · exact ⟨l,by simp [jump,Step.exec,show v.reg 29 = .scalar 0 from res,vn,tag,vp,vh,lk,left],
        by simp [Change,Store.put]⟩
    · exact ⟨r,by simp [jump,Step.exec,show v.reg 29 = .scalar 1 from res,vn,tag,vp,vh,lk,right],
        by simp [Change,Store.put]⟩
  obtain ⟨d,exec,change⟩ := dest
  have last : (jump.toRoutine 27).Runs v (v.put 24 d) 3 v.size := (Step.sound _ _ exec).1
  exact ⟨_,(Routine.seq_runs 27 first (Routine.seq_runs 27 pr last)).mono
    (by omega) (by simp [Store.size,vh,uh,heap]),vh,by simp +decide [Store.put,vn],
    by simp +decide [Store.put,same.2 28 (by decide),u],change⟩

theorem Cell.live {pair : Word × Word} {l r b : Word} (a : Cell h valid p pair l r b) :
    p ≠ .nil := by
  obtain ⟨_,_,eq,_⟩ := a.stored
  simp [eq]

theorem path_runs {color : Code} {cost k : ℕ} {s : Mem} {out : OracleArray.ProbeTree.Answer Word}
    (oracle : ReadsColor (Direct h valid) color test cost) (path : Path h valid test p out k)
    (heap : s.heap = h) (pc : s.reg 24 = p) (nil : s.reg 27 = .nil) :
    ∃ t, (scanRoutine color).Runs s t ((2*cost+34)*k+1) s.size ∧ t.heap = h ∧
      t.reg 27 = .nil ∧ t.reg 28 = s.reg 28 ∧ Result h valid t out := by
  induction path generalizing s with
  | hit row seen | pause row seen =>
    obtain ⟨u,run,hu,nu,stable,chg⟩ := round_runs oracle row heap pc nil
    rw [seen] at chg
    have ne : s.reg 24 ≠ s.reg 27 := by rw [pc,nil];exact row.live
    have eq : u.reg 24 = u.reg 27 := chg.1.trans nu.symm
    have done := whileNeq_done (g:=27) (body:=round color) eq
    refine ⟨u,(whileNeq_step ne run done).mono (by omega) (by simp [Store.size,heap,hu]),hu,nu,stable,?_⟩
    first
    | exact chg.2
    | exact ⟨chg.2.1,by rwa [chg.2.2]⟩
  | left row seen tail ih | right row seen tail ih =>
    obtain ⟨u,run,hu,nu,stable,chg⟩ := round_runs oracle row heap pc nil
    rw [seen] at chg
    have ne : s.reg 24 ≠ s.reg 27 := by rw [pc,nil];exact row.live
    obtain ⟨t,loop,ht,nt,keep,out⟩ := ih hu chg nu
    exact ⟨t,(whileNeq_step ne run loop).mono (by rw [Nat.mul_succ];omega)
      (by simp [Store.size,heap,hu]),ht,nt,keep.trans stable,out⟩

theorem scanRoutine_runs {color : Code} {cost : ℕ} {s : Mem} {node : Node Word}
    (oracle : ReadsColor (Direct s.heap valid) color test cost)
    (linked : Linked s.heap valid (s.reg 24) node) (nil : s.reg 27 = .nil)
    (ok : (walk test node).1 ≠ .invalid) :
    ∃ t, (scanRoutine color).Runs s t ((2*cost+34)*(2*(walk test node).2)+1) s.size ∧
      t.heap = s.heap ∧ t.reg 27 = .nil ∧ t.reg 28 = s.reg 28 ∧ Result s.heap valid t (walk test node).1 := by
  obtain ⟨k,path,le⟩ := linked_path linked ok
  obtain ⟨t,run,rest⟩ := path_runs oracle path rfl rfl nil
  exact ⟨t,run.mono (by gcongr) le_rfl,rest⟩

end Scan
end DCH.Unified.Merger.Splitter
