module

public import DCH.Splitter.ProbeCap
import Mathlib.Tactic

/-! Resolve every tie in a level-linked splitter exactly as in the original recorded search. No reconstruction occurs on a pause. Success replays only the latest covered coloring and the current coloring, with all threshold searches and the final leaf search charged. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Interval
open FingerTree
variable {ι : Type} {t : Links ι ℕ} {L : Layout t}


variable {w : Span L} {col later : ProtectedColoring w.size} {prev now : Bits}
  {st : State col} {i : ℕ}

inductive Outcome (w : Span L) (later : ProtectedColoring w.size)
  | pause (next : Closed w later)
  | split (finger : ι)
  | invalid

def select (s : Closed w col) (hm : col.Shrinks later) (prev now : Bits) :
    Outcome w later × ℕ :=
  let scan := run (s.position.shrink (Span.pad_changes hm))
  match scan.reply with
  | .pause next _ => (.pause ⟨s.ends,next⟩,scan.rounds)
  | .found _ _ =>
    let res := retry s.ends prev now (2*w.size+8) 1
    match res.1 with
    | none => (.invalid,scan.rounds+res.2)
    | some j =>
      let leaf := find t (w.base+j-1) L.rootHeight s.ends.first s.ends.last
      (.split leaf.1,scan.rounds+res.2+leaf.2+3)

def reserve (n : ℕ) := 386*SplitArray.potential n+4*n+5

def Closed.energy (s : Closed w col) := reserve w.size-s.position.moves

theorem Closed.energy_add (s : Closed w col) : s.energy+s.position.moves=reserve w.size := by
  have := s.position.moves_le
  unfold energy reserve
  omega

@[simp] theorem close_energy (e : Ends w) : (close e).energy=reserve w.size := rfl

theorem on_pause (s : Closed w col) (hm : col.Shrinks later)
    (prev now : Bits) (cover : Replay.Covered later) :
    ∃next k,select s hm prev now=(.pause next,k) ∧
      k+next.energy≤s.energy+1 := by
  let scan := run (s.position.shrink (Span.pad_changes hm))
  have fee := scan.contract
  unfold select
  dsimp only
  rw [show run (s.position.shrink (Span.pad_changes hm))=scan from rfl]
  cases e : scan.reply with
  | found j hit => exact (cover _ (Span.within hit).2.2).elim
  | pause next all =>
    rw [e] at fee
    simp only [Position.shrink_moves] at fee
    let next' : Closed w later := ⟨s.ends,next⟩
    have saved := next'.energy_add
    change next'.energy+next.moves=_ at saved
    have := s.energy_add
    exact ⟨next',scan.rounds,rfl,by omega⟩

theorem on_split (keys : Ranked L) (s : Closed w col) (hm : col.Shrinks later)
    (before : ∀j,prev j=(w.pad col).inspect j)
    (after : ∀j,now j=(w.pad later).inspect j)
    (held : Replay.ValidHistory st) (f : Oracle later) {hit : later.Uncolored i}
    (obs : ((st.shrink hm).query f).reply=.split i hit) :
    ∃leaf k,select s hm prev now=(.split leaf,k) ∧
      L.height leaf=0 ∧ L.start leaf=w.base+i-1 ∧
      s.position.moves+k≤1158*SplitterTree.limit w.size i+2321 := by
  obtain ⟨need,path,needBound,old⟩ := Replay.success held hm f obs
  have actual := (w.offset later i).mpr hit
  have within := Span.within actual
  let current := s.position.shrink (Span.pad_changes hm)
  let scan := run current
  have peak := old_peak held s.position
  have rounds := successful_rounds current actual
  have small : allowance w (w.base+i)=SplitterTree.limit w.size i := by simp [allowance]
  rw [small] at rounds
  have limited : SplitterTree.limit w.size i≤w.size+1 := by
    have := Nat.log2_le_self (min i (w.size+1-i))
    have := hit.real
    unfold SplitterTree.limit
    omega
  let r := retry s.ends prev now (2*w.size+8) 1
  obtain ⟨found,fee⟩ := retry_spec keys s.ends before after path (2*w.size+8) 1
    (by decide) (by omega) (by omega) (by omega)
  let z := find t (w.base+i-1) L.rootHeight s.ends.first s.ends.last
  obtain ⟨rank,height,cost⟩ := find_spec s.ends (keys.key actual) within.1 within.2.1
  rw [small] at cost
  refine ⟨z.1,scan.rounds+r.2+z.2+3,?_,height,rank,?_⟩
  · unfold select
    dsimp only
    rw [show run (s.position.shrink (Span.pad_changes hm))=scan from rfl]
    cases e : scan.reply with
    | pause _ all => exact (all _ actual).elim
    | found _ _ => dsimp only;rw [found]
  · change current.moves+scan.rounds≤2*max current.peak _+2 at rounds
    have same : current.moves=s.position.moves := s.position.shrink_moves _
    have same' : current.peak=s.position.peak := s.position.shrink_peak _
    change r.2+144*1≤_ at fee
    change z.2≤_ at cost
    omega

theorem pay_split (keys : Ranked L) (s : Closed w col) (hm : col.Shrinks later)
    (before : ∀j,prev j=(w.pad col).inspect j)
    (after : ∀j,now j=(w.pad later).inspect j)
    (held : Replay.ValidHistory st) (f : Oracle later) {hit : later.Uncolored i}
    (obs : ((st.shrink hm).query f).reply=.split i hit) :
    ∃leaf k,select s hm prev now=(.split leaf,k) ∧
      L.height leaf=0 ∧ L.start leaf=w.base+i-1 ∧
      k+reserve i+reserve (w.size+1-i)≤s.energy+6000 := by
  obtain ⟨leaf,k,ok,height,rank,work⟩ := on_split keys s hm before after held f obs
  refine ⟨leaf,k,ok,height,rank,?_⟩
  have := hit.real
  have split := SplitArray.split_credit i (w.size+1-i)
  rw [show i+(w.size+1-i)=w.size+1 by omega] at split
  have ext := sizeCredit_extend w.size
  have old := s.energy_add
  unfold sizeCredit at ext
  unfold reserve at old ⊢
  unfold SplitterTree.limit at work
  omega

end Interval
end DCH.OracleArray.ProbeTree
