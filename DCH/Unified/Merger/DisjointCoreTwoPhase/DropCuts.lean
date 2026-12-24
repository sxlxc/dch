module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ReleaseTrace
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Retain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open DCH.Unified.JoinDelete
open scoped Classical

variable {s : State} {z : SiteData} {p w : Word} {h f : Heap}

/-- A cut-to-cut fragment has no live splitter. Its two descriptors
(including any line children) are owned exclusively by the header. -/
structure Cuts (h : Heap) (z : SiteData) (p w : Word) : Prop where
  head : h.lookup z.addr = some (siteRow z p w (.ptr z.addr))
  rows : Cleanup.RetiredSites h (.ptr z.addr) [z]
  empty : z.storage = ∅
  plain : z.owner = none

theorem discard_runs (cur : saved s (arg 3) = .ptr z.addr)
    (zero : saved s (arg 9) = .nil) (part : Split s.heap h f) (rows : Cuts h z p w) :
    ∃ t, packBody.Runs s t 378 s.size ∧ t.heap = f ∧ t.size + h.keys.card = s.size ∧
      saved t (arg 3) = w ∧ ∀ i, i ≠ arg 3 → saved t i = saved s i := by
  let u := s.put (port 0) (.ptr z.addr)
  let v := u.put (slot (arg 3)) w
  have bank : saved u = saved s := by funext i;exact Function.update_of_ne (apart _ _) ..
  have pos : u.reg (port 0) = .ptr z.addr := by simp [u,Store.put]
  have ne : u.reg (port 0) ≠ u.reg (slot (arg 9)) := by
    change _ ≠ saved u (arg 9)
    rw [pos,bank,zero];simp
  have one := rRead_runs s (slot (arg 3)) 7 (port 0) cur (part.read rows.head)
  have two := rRead_runs u (port 0) 1 (slot (arg 3)) pos (part.read rows.head)
  have ptr : v.reg (port 0) = .ptr z.addr :=
    (Function.update_of_ne (apart (arg 3) 0).symm w u.reg).trans pos
  obtain ⟨t,three,hp,sz,keep⟩ := Cleanup.routine_runs (s:=v) part (by rw [ptr];exact rows.rows.owns)
  have cost : Cleanup.retired.rate * (1+h.keys.card) ≤ 372 := by
    have cap : h.keys.card ≤ 5 * [z].length := rows.rows.size.2
    rw [show Cleanup.retired.rate = 62 from rfl]
    simp only [List.length_singleton] at cap
    omega
  have same : u.reg (port 0) = u.reg (slot (arg 3)) := by rw [pos,← reg_saved,bank,cur]
  have cut := ifEq_true (Q:=classifyJob) same (Routine.seq_runs (port 27) two three)
  have go := Routine.seq_runs (port 27) one (ifEq_false (P:=regularBody) ne cut)
  refine ⟨t,go.mono (by omega) (by change max s.size (max s.size (max s.size (max s.size s.size))) ≤ _;omega),
    hp,sz,by rw [keep];exact Function.update_self ..,?_⟩
  intro i diff
  rw [keep,← bank]
  exact Function.update_of_ne (show slot i ≠ slot (arg 3) from
    fun e => diff (Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))) ..

theorem discard_releases (cur : saved s (arg 3) = .ptr z.addr)
    (zero : saved s (arg 9) = .nil) (part : Split s.heap h f) (rows : Cuts h z p w) :
    ∃ t, Hardware.Audited packBody s t 378 s.size ∧ t.heap = f ∧
      (∀ i ∈ h, i ∉ t.heap) ∧ t.size + h.keys.card = s.size ∧ saved t (arg 3) = w := by
  obtain ⟨t,run,hp,sz,ptr,_⟩ := discard_runs cur zero part rows
  exact ⟨t,Hardware.audited run,hp,by rw [hp];exact part.sep,sz,ptr⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
