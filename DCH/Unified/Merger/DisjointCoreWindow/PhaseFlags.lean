module
public import DCH.Unified.Merger.DisjointCoreWindow.CursorRoute
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace Handoff

open FingerTree24Mut (Step)


def cell (i : Fin 35) : Fin R_win :=
  ⟨CertRefine.Color.R + i.val, by
    have cap : CertRefine.Color.R ≤ spare := by
      unfold spare
      apply le_trans _ (MergerReplace.allowance _).property
      omega
    unfold R_win;omega⟩

theorem cells {i j} : cell i = cell j ↔ i = j := by
  simp [cell,Fin.ext_iff]

theorem apart {i : Fin 124} (h : i.val < 32) (j) : win i ≠ cell j := by
  intro e
  have eq : i.val = 32 + SymbolicApply.MarkRegs + j.val := congrArg Fin.val e
  omega

def flags (z : SiteData) := ({z with closed := true}.flags,{z with closed := false}.flags)

theorem same_polarity {y z : SiteData} (eq : (flags y).1 = (flags z).1) :
    y.polarity = z.polarity := by
  have e := congrArg (fun w => Cursor.opposite w Cursor.evens) eq
  simp only [flags,Cursor.opposite_flags] at e
  simpa using e

/-- A single shared pair of saved flags forces uniform polarity. -/
theorem uniform {zs : List SiteData} {a b : Word}
    (h : ∀ z ∈ zs, a = {z with closed := true}.flags ∧ b = {z with closed := false}.flags) :
    ∀ y ∈ zs, ∀ z ∈ zs, y.polarity = z.polarity :=
  fun y my z mz => same_polarity (y:=y) (z:=z) ((h y my).1.symm.trans (h z mz).1)

def codes : List ℝ := [0,1,4,5,8,9,12,13]

def lookup (w : Word) : List ℝ → Word × Word
  | [] => (.nil,.nil)
  | n::ns => if w = .scalar n ∨ w = .scalar (n+2) then (.scalar (n+2),.scalar n)
    else lookup w ns

theorem lookup_flags (z : SiteData) : lookup z.flags codes = flags z := by
  simp only [flags,SiteData.flags]
  generalize z.closed = c
  generalize z.polarity = p
  generalize z.leftUsed = l
  generalize z.rightUsed = r
  cases c <;> cases p <;> cases l <;> cases r <;> norm_num [lookup,codes,Bool.toNat]

def decode : List ℝ → Step R_win 10
  | [] => .seq (.clear (cell 1)) (.clear (cell 4))
  | n::ns => .seq (.const n (cell 4)) (.seq (.const (n+2) (cell 1))
    (.ifEq (win 5) (cell 4) .skip (.ifEq (win 5) (cell 1) .skip (decode ns))))

variable {s t : Store R_win 10}

def Kept (s t : Store R_win 10) :=
  ∀ i, i ≠ cell 1 → i ≠ cell 4 → i ≠ win 5 → t.reg i = s.reg i

theorem decode_exec (xs : List ℝ) (s : Store R_win 10) :
    ∃ t, (decode xs).exec s = some t ∧ t.heap = s.heap ∧ Kept s t ∧
      (t.reg (cell 1),t.reg (cell 4)) = lookup (s.reg (win 5)) xs := by
  have diff : cell 4 ≠ cell 1 := by simp +decide [cells]
  induction xs generalizing s with
  | nil =>
    refine ⟨(s.put (cell 1) .nil).put (cell 4) .nil,rfl,rfl,?_,?_⟩
    · intro i a b _;simp [Store.put,a,b]
    simp [Store.put,Ne.symm diff,lookup]
  | cons n ns ih =>
    let u := (s.put (cell 4) (.scalar n)).put (cell 1) (.scalar (n+2))
    have keep : Kept s u := by intro i a b _;simp [u,Store.put,a,b]
    have flag : u.reg (win 5) = s.reg (win 5) := by
      simp [u,Store.put,apart (i:=5) (by decide)]
    have l : u.reg (cell 4) = .scalar n := by simp [u,Store.put,diff]
    have r : u.reg (cell 1) = .scalar (n+2) := by simp [u,Store.put]
    by_cases hit : s.reg (win 5) = .scalar n ∨ s.reg (win 5) = .scalar (n+2)
    · refine ⟨u,?_,rfl,keep,by rw [lookup,ite_eq_left hit,l,r]⟩
      change (if u.reg (win 5) = u.reg (cell 4) then some u else
        if u.reg (win 5) = u.reg (cell 1) then some u else (decode ns).exec u) = _
      rw [flag,l,r];split_ifs <;> tauto
    obtain ⟨t,ev,hp,safe,ans⟩ := ih u
    refine ⟨t,?_,hp,fun i a b c => (safe i a b c).trans (keep i a b c),?_⟩
    · change (if u.reg (win 5) = u.reg (cell 4) then some u else
        if u.reg (win 5) = u.reg (cell 1) then some u else (decode ns).exec u) = _
      rw [flag,l,r,ite_eq_right (not_or.mp hit).1,ite_eq_right (not_or.mp hit).2,ev]
    rw [ans,flag,lookup,ite_eq_right hit]

end Handoff

end DCH.Unified.Merger.DisjointCoreWindow
