module
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningDispatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.Opening
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

abbrev Mem := Store R_win 10

/-- The four words for each site are kept above the phase handoff bank. -/
def slot (n : ℕ) (i : Fin 4) : Fin R_win :=
  ⟨CertRefine.Color.R + 35 + 4 * min n 31 + i.val,by
    have cap := (MergerReplace.allowance (predicateBank + PointerBridgeSearch.PtrRegs +
      SymbolicApply.ApplyRegs + SymbolicCreate.CreateRegs + CertRefine.Color.R)).property
    change _ < 124 + (MergerReplace.allowance _).val
    unfold predicateBank SymbolicApply.ApplyRegs SymbolicApply.MarkRegs predRegs at cap ⊢
    omega⟩

def ends (s : Mem) (n : ℕ) : Cursor.Ends :=
  ⟨s.reg (slot n 0),s.reg (slot n 1),s.reg (slot n 2),s.reg (slot n 3)⟩

def stage (n : ℕ) : Step R_win 10 := .seqList [
  .copy (win 4) (win 32),.copy (slot n 0) (win 33),.copy (slot n 1) (win 34),
  .copy (slot n 2) (win 35),.copy (slot n 3) (win 36),.read (win 4) 4 (win 0),.clear (win 27)]

def one (d : Bool) (n : ℕ) : Routine R_win 10 :=
  .seq (win 8) ((stage n).toRoutine (win 8)) ((dispatch d).bank spare)

def High (s t : Mem) := ∀ i : Fin R_win, 37 ≤ i.val → t.reg i = s.reg i

variable {s t : Mem} {z : SiteData} {w : Word}

theorem slot_high (n i) : 37 ≤ (slot n i).val := by
  simp only [slot,CertRefine.Color.R];omega

theorem High.ends_eq (high : High s t) : ends t = ends s := by
  funext n; simp only [ends,high _ (slot_high _ _)]

theorem stage_runs (input : Ready s.heap z w) (cur : s.reg (win 4) = .ptr z.addr) (n : ℕ) :
    ∃ u, ((stage n).toRoutine (win 8)).Runs s u 13 s.size ∧ u.heap = s.heap ∧
      High s u ∧ (windowBank u).reg 32 = .ptr z.addr ∧ (windowBank u).reg 0 = z.handle ∧
      (windowBank u).reg 27 = .nil ∧ slots (windowBank u) = ends s n := by
  obtain ⟨_,_,rows⟩ := input.rows
  let u := ((((((s.put (win 32) (s.reg (win 4))).put (win 33) (s.reg (slot n 0))).put
    (win 34) (s.reg (slot n 1))).put (win 35) (s.reg (slot n 2))).put (win 36)
    (s.reg (slot n 3))).put (win 0) z.handle).put (win 27) .nil
  have ne (i : Fin 4) (j : Fin 124) (lt : j.val < 37) : slot n i ≠ win j :=
    fun e => (Nat.not_le_of_lt lt) (show 37 ≤ (win j).val from e ▸ slot_high n i)
  have ev : (stage n).exec s = some u := by
    simp +decide [stage,Step.seqList,Step.exec,u,Store.put,ne,cur,rows.site,
      show ∀ a b, siteRow z a b .nil .nil w 4 = z.handle from fun _ _ => rfl]
  refine ⟨u,(Step.sound _ _ ev).1,rfl,?_,cur,rfl,rfl,rfl⟩
  intro i hi
  have diff (j : Fin 124) (lt : j.val < 37) : i ≠ win j :=
    fun e => (Nat.not_le_of_lt lt) (show 37 ≤ (win j).val from e ▸ hi)
  simp +decide [u,Store.put,diff]

theorem one_runs (input : Ready s.heap z w) (cur : s.reg (win 4) = .ptr z.addr) (n : ℕ) :
    ∃ t y m gone, (one z.polarity n).Runs s t 81 s.size ∧ High s t ∧
      t.reg (win 4) = w ∧ Change z y m gone ∧ Placed t.heap y w (ends s n) ∧
      Effect s.heap t.heap [z] gone := by
  obtain ⟨u,first,hp,high,pos,ptr,nil,eq⟩ := stage_runs input cur n
  have rd : Ready (windowBank u).heap z w := hp.symm ▸ input
  obtain ⟨v,y,m,gone,run,done⟩ := dispatch_runs rd pos ptr nil
  let ext := u.extra (R:=124) (K:=spare)
  have call := (dispatch z.polarity).bank_runs ext run
  rw [show (windowBank u).extend ext = u from Store.extend_base _] at call
  refine ⟨_,y,m,gone,(Routine.seq_runs (win 8) first call).mono le_rfl
    (max_le le_rfl first.output_size),?_,?_,done.change,eq ▸ done.placed,?_⟩
  · intro i hi
    refine Eq.trans ?_ (high i hi)
    by_cases lt : i.val < 124
    · let j : Fin 124 := ⟨i.val,lt⟩
      rw [show i = win j from Fin.ext rfl]
      simpa [win,Store.extend,windowBank,Store.base] using done.above j hi
    let j : Fin spare := ⟨i.val-124,by have := i.isLt;unfold R_win at *;omega⟩
    rw [show i = Fin.natAdd 124 j from Fin.ext (by simp [j];omega)]
    simp [ext,Store.extend,Store.extra]
  · simpa [win,Store.extend] using done.next
  rw [← hp];exact done.effect

end DCH.Unified.Merger.DisjointCoreWindow.Opening
