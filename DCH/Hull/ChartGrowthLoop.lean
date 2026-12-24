module

public import DCH.Hull.ChartGrowthRead
import Mathlib.Tactic

/-! A finite reinsertion loop. Each call protects the unprocessed input,
old allocation list and caller frame. The final credit is paid by this loop. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth
open PointerMachine HeapFrame Parametric
open Merger.Physical.BridgeCode
open scoped Classical

variable {K : ℕ} {H : Type} {D : ℕ → ℕ} {hp : Parametric.Heap H D} {X : Index hp}

namespace Editor
variable (P : Editor X K)

def body : Code K := .seq (io 0) (read.code (io 0)) (P.add.bank 4)
def replay : Code K := .repeatWhile more (aux 3) P.body

theorem extent {B n cr s owned frame} (ok : P.state B n cr ⟨(s : Buffer K).base.extra,owned⟩)
    (eq : s.heap=owned ∪ frame) : s.size ≤ P.C*(1+n)+(frame : Rows 6).keys.card := by
  have cap : owned.keys.card≤P.C*(1+n) := P.size ok
  unfold Store.size
  rw [eq,Finmap.keys_union]
  exact (Finset.card_union_le ..).trans (Nat.add_le_add_right cap _)

theorem replay_runs (s : Buffer K) {B n cr owned old head} (ps : List Point)
    (ok : P.state B B.card cr ⟨s.base.extra,owned⟩) (eq : s.heap=owned ∪ old)
    (apart : owned.Disjoint old) (cursor : Cursor old s ps head)
    (new_ : ∀ p∈ps,p∉B) (nd : ps.Nodup) (count : B.card+ps.length=n) :
    ∃ t data credit work, P.replay.Runs s t work (P.C*(1+n)+old.keys.card) ∧
      t.heap=data ∪ old ∧ data.Disjoint old ∧
      P.state (B ∪ ps.toFinset) n credit ⟨t.base.extra,data⟩ ∧
      t.reg (aux 0)=head ∧ work+credit≤cr+ps.length*(P.C*logBudget n+13)+1 := by
  induction ps generalizing s B cr owned with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at count
    subst n
    exact ⟨s,owned,cr,1,(Routine.while_done cursor.done_).mono le_rfl (P.extent ok eq),eq,apart,
      by simpa using ok,cursor.first,by simp [Nat.add_comm]⟩
  | cons p ps ih =>
    have keep (i row) (rd : old.lookup i=some row) : s.heap.lookup i=some row := by
      rw [eq,Finmap.lookup_union_right (fun h => apart i h (Finmap.mem_of_lookup_eq_some rd)),rd]
    obtain ⟨a,read_,heap,regs,arg,after⟩ := read_runs s cursor keep
    have live : P.state B B.card cr ⟨a.base.extra,owned⟩ := regs ▸ ok
    have fresh := new_ p List.mem_cons_self
    obtain ⟨u,h,c,k,run,mem,dis,next_,pay⟩ := P.insert a.base (heap.trans eq) apart live p fresh arg
    let b := u.extend a.extra
    have ins := P.add.bank_runs a.extra run
    rw [Store.extend_base] at ins
    have step := Routine.seq_runs (io 0) read_ ins
    have left (q) (hq : q∈ps) : q∉Insert.insert p B := by
      have ne : q≠p := fun e => (List.nodup_cons.mp nd).1 (e ▸ hq)
      simp [ne,new_ q (.tail p hq)]
    have card := Finset.card_insert_of_notMem fresh
    have live' : P.state (Insert.insert p B) (Insert.insert p B).card c ⟨b.base.extra,h⟩ := by
      simpa only [b,Store.base_extend,card] using next_
    simp only [List.length_cons] at count
    have sum : (Insert.insert p B).card+ps.length=n := by omega
    obtain ⟨t,data,credit,work,loop,heap',apart',result,first,paid⟩ :=
      ih b live' mem dis (after.bank u) left (List.nodup_cons.mp nd).2 sum
    have go := Routine.while_step cursor.go step loop
    have cap := P.extent ok eq
    have le : B.card≤n := by omega
    have bound := Nat.mul_le_mul_left P.C (Nat.add_le_add_left le 1)
    have sz : b.size≤P.C*(1+B.card)+old.keys.card := run.output_size
    have merge : Insert.insert p B ∪ ps.toFinset = B ∪ (p::ps).toFinset := by
      ext x; simp
    rw [merge] at result
    refine ⟨t,data,credit,10+1+k+2+work,go.mono le_rfl ?_,heap',apart',result,first,?_⟩
    · change max (max s.size _) (max b.size _)≤_
      omega
    · have lg := Nat.mul_le_mul_left P.C (Rebuild.logBudget_mono le)
      rw [List.length_cons,Nat.succ_mul]
      omega

end Editor

end DCH.Primal.Physical.ChartIndex.Growth
