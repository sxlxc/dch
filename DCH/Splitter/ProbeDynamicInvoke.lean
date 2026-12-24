module

public import DCH.Splitter.ProbeDynamicPathRun
import Mathlib.Tactic

/-! An actual ordinary query first follows the retained search finger, then resolves the reference rank only on success. Both output trees are repaired on the same run. Fresh trees need zero search credit regardless of their shape. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

variable {n cap spent : ℕ} {c d : ProtectedColoring n} {row : ℕ → α}
  {s : Finger α} {t : Tape α} {prev now : α → Bool × Bool} {tree : Tower α 0}
  {st : State c}

theorem realizes (arr : Fits row 0 n (items tree)) (live : Marks n row prev c) :
    Realizes tree prev c := by
  have eq := arr.1
  rw [Nat.zero_add] at eq
  refine ⟨eq,?_⟩
  intro i h
  rw [arr.2 i h,Nat.zero_add,live _ (by omega)]

def fresh (row : ℕ → α) (tree : Tower α 0) : Finger α := ⟨row 0,.rise tree⟩

theorem ready (arr : Fits row 0 n (items tree)) :
    Resident row (Slice.all n) 0 0 (fresh row tree) := by
  refine ⟨0,n,0,le_rfl,⟨Nat.zero_le _,le_rfl,Nat.zero_le _,le_rfl⟩,
    by simp,by simp,⟨rfl,rfl⟩,rfl,?_⟩
  change Fits row 0 n (values false tree)
  rw [values_zero]
  exact arr

def account (st : State c) (spent : ℕ) := 20000*st.moves-(spent-11)

@[simp] theorem no_fresh_fee : account (State.start (Slice.all n)) 0=0 := rfl

inductive Answer (α : Type)
  | pause (p : Finger α)
  | split (u : Pieces α)

inductive Invoke (tree : Tower α 0) (n : ℕ) (t : Tape α) (s : Finger α)
    (prev now : α → Bool × Bool) : Answer α → ℕ → Prop
  | pause {p k} (path : Walk t now s (some p) k) :
      Invoke tree n t s prev now (.pause p) k
  | split {p a b k i} (path : Walk t now s none a) (find : Retry tree n prev now 1 i b)
      (cut : AtRank tree n i p k) : Invoke tree n t s prev now (.split p) (a+b+k)

def Corresponds (tree : Tower α 0) (row : ℕ → α) (st : State c) (spent rounds cost : ℕ) :
    State.Reply d → Answer α → Prop
  | .pause next _,.pause p => ∃u,Resident row d (next.moves+2) u p ∧
      Replay.ValidHistory next ∧ cost+account next u≤account st spent+20000*rounds
  | .split i _,.split p => p.Valid (items tree) i ∧
      cost+p.bank≤bank tree+account st spent+20000*rounds
  | _,_ => False

theorem invoke (arr : Fits row 0 n (items tree)) (ok : t.Maps n row)
    (before : Marks n row prev c) (live : Marks n row now d)
    (resident : Resident row c cap spent s) (held : Replay.ValidHistory st)
    (hm : c.Shrinks d) (f : Oracle d) :
    let r := (st.shrink hm).query f
    ∃out cost,Invoke tree n t s prev now out cost ∧
      Corresponds tree row st spent r.rounds cost r.reply out := by
  dsimp only
  have charged := ((st.shrink hm).query f).account
  have pos : 0<((st.shrink hm).query f).rounds := by
    rw [State.query];split <;> dsimp only <;> omega
  cases eq : ((st.shrink hm).query f).reply with
  | pause next cover =>
    rw [eq] at charged
    simp only [State.shrink_moves] at charged
    have saved := held.saved hm f eq
    have near : NearColor d next.moves := saved.2.1.near.terminal saved.2.2
    obtain ⟨out,k,run,count,paid,reply⟩ :=
      walk ok live (resident.resume held hm (by omega : st.moves+2≤next.moves+2)) near.bound
    cases out with
    | none =>
      obtain ⟨i,hit⟩ := reply
      exact (cover i hit).elim
    | some p =>
      obtain ⟨_,ready_⟩ := reply
      exact ⟨_,_,.pause run,_,ready_,saved,by unfold account;omega⟩
  | split i hit =>
    have limit := (Replay.rank_limit held hm f eq).2
    obtain ⟨out,k,run,count,paid,reply⟩ := walk ok live
      (resident.resume held hm (by omega : st.moves+2≤st.moves+((st.shrink hm).query f).rounds+2))
      (gap_bound hit limit)
    cases out with
    | some p => exact (reply.1 i hit).elim
    | none =>
      have test := realizes arr live
      obtain ⟨j,find,bill⟩ := retry held hm (realizes arr before) test f eq
      obtain ⟨p,u,cut,parts,fee⟩ := at_rank test.size hit.real
      exact ⟨_,_,.split run find cut,parts,by unfold account;omega⟩

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
