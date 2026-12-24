module

public import DCH.Splitter.ProbeDynamicStageResult
import Mathlib.Tactic

/-! The initial join followed by its first specialized split. Both old pointer trees are supplied intact. The transfer charge is paid from the newly inserted cells and a suspended answer keeps only the untransferred suffix. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

variable {β : Type} {xs : List β} {j : SplitterJoin.Closed xs} {c : ProtectedColoring xs.length}
  {t : Tape α} {row : ℕ → α} {test : α → Bool × Bool} {z : Joined α}

inductive Output (α : Type)
  | pause (z : Joined α)
  | cut (p : Pieces α)

def Output.credit : Output α → ℕ
  | .pause z => z.saved
  | .cut p => p.bank

inductive Special (z : Joined α) (t : Tape α) (test : α → Bool × Bool) (h : Input α)
    (a b : ℕ) : Output α → ℕ → Prop
  | pause {m} (scan : Stage t test h.left none m) :
      Special z t test h a b (.pause (transfer z m).1) (2*m+2+(transfer z m).2)
  | split {m p i k} (scan : Stage t test h.left (some p) m)
      (rank : Seek t p h.left h.right a (b+1) i k) :
      Special z t test h a b (.cut (center z.left z.fresh z.right a i p).1)
        (2*m+2+k+(center z.left z.fresh z.right a i p).2)

def Matches (z : Joined α) (reply : SplitterJoin.Reply xs) : Output α → Prop
  | .pause next => ∃later : SplitterJoin.Closed xs,
      reply=SplitterJoin.Reply.suspended later ∧ next.rows=z.rows ∧
      next.start=later.blocks.left.size ∧ next.stop=later.stop
  | .cut p => ∃i,SplitterJoin.SplitAt i reply ∧ p.Valid z.rows i

theorem special (ok : t.Maps xs.length row) (unique : Unique row xs.length)
    (seq : Fits row 0 xs.length z.rows) (l : z.start=j.blocks.left.size) (r : z.stop=j.stop)
    (bits : Marks xs.length row test c) (hm : j.colors.Shrinks c) :
    ∃out fee,Special z t test (front row xs.length j.blocks.left.size j.stop)
      j.blocks.left.size j.stop out fee ∧ Matches z (j.split c hm).val.reply out ∧
      fee+out.credit≤z.saved+55 := by
  let q := SplitterJoin.query c j.blocks.left.size j.stop (j.valid.shrinks hm)
  have run := stage ok bits (j.valid.shrinks hm)
  have compatible := agreed hm
  have hq := SplitterJoin.query_correct (j.valid.shrinks hm)
  have finger : q.finger=j.blocks.left.size+q.transfers := hq.1
  have limit : q.finger≤j.stop := hq.2.1
  have info := hq.2.2
  have bound := j.valid.bracket.bounded
  have across : j.blocks.left.size+z.fresh.length=j.stop := by rw [←l];exact r
  have short : q.transfers≤z.fresh.length := by omega
  unfold Agreed at compatible
  cases seen : q.outcome with
  | suspended =>
    simp only [q] at seen
    simp only [seen] at run info compatible
    obtain ⟨later,eq,first_,last_⟩ := compatible
    obtain ⟨items_,rank,stop,saved⟩ := transfer_spec z short
    refine ⟨_,_,.pause (m:=q.transfers) run,⟨later,eq,items_,?_,stop.trans (r.trans last_.symm)⟩,?_⟩
    · rw [rank,l,first_]
      exact finger.symm
    · rw [Output.credit]
      omega
  | found i =>
    simp only [q] at seen
    simp only [seen] at run info compatible
    have ok_ : c.Uncolored i ∧ (i=q.finger ∨ i=q.finger+1) := info
    have live := ok_.1.real
    have bounds : j.blocks.left.size ≤ i ∧ i≤j.stop+1 := by omega
    obtain ⟨k,seek_,cost⟩ := seek ok unique _ _ bounds.1 bounds.2 (by omega)
    have len : z.rows.length=xs.length := by simpa only [Nat.zero_add] using seq.1
    have hit : z.rows[i-1]?=some (row i) := by
      rw [List.getElem?_eq_getElem (by omega),seq.2,Nat.zero_add,Nat.sub_add_cancel (by omega)]
    rw [Joined.rows,List.length_append,List.length_append] at len
    change (items z.left).length=j.blocks.left.size at l
    obtain ⟨valid_,budget⟩ := center_spec (l:=z.left) (r:=z.right) (fresh:=z.fresh)
      hit live.1 (by omega) (by omega)
    rw [l] at valid_ budget
    refine ⟨_,_,.split (m:=q.transfers) run seek_,⟨i,compatible,valid_⟩,?_⟩
    rw [Output.credit,Joined.saved]
    omega

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
