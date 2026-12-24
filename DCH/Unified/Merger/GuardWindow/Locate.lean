module

public import DCH.Unified.Merger.GuardWindow.Seek
public import DCH.Merger.RemoveBypasses
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

open GuardSeek RemoveBridges

/-- The sign cache is nil on an outward edge. An inward edge has a
direct equality incidence. Nil source anchors denote the exterior. -/
inductive Incident (h : Rows 10) (d : Bool) : Word → Word → Prop
  | exterior : Incident h d .nil .nil
  | inward {i row j} (lk : h.lookup i = some row) (tag : row 0 ≠ .nil)
      (eq : row 3 = .ptr j) : Incident h d (.ptr i) (.ptr j)
  | outer {S V : Finset Point} {G : Finset Shortcut} {loc : SiteEnd S V G → ℕ}
      {xs : List (GuardSeek.Row S V G)} {r p i row}
      (lk : h.lookup i = some row) (tag : row 0 = .nil) (src : row 2 = GuardSeek.head xs)
      (path : Thread10 h d loc xs) (hit : found xs = some r) (guard : r.guard = some p)
      (cap : (skips xs).length ≤ 23) : Incident h d (.ptr i) (.ptr (loc p))

def one (d : Bool) : Routine 16 10 :=
  ifEq 0 8 (.skip 16 10) (.seq 8 (rRead 0 0 2)
    (ifEq 2 8 (.seq 8 (rRead 0 2 0) (seek10 d)) (rRead 0 3 0)))

theorem one_runs {s : Mem} {d : Bool} {out : Word} (nil : s.reg 8 = .nil)
    (route : Incident s.heap d (s.reg 0) out) :
    ∃ t, (one d).Runs s t 78 s.size ∧ Kept s t ∧ t.reg 0 = out := by
  generalize a : s.reg 0 = w at route
  cases route with
  | exterior =>
    exact ⟨s,(ifEq_true (a.trans nil.symm) (Routine.skip_runs s)).mono
      (by decide) (max_le le_rfl le_rfl),⟨rfl,fun _ _ _ => rfl⟩,a⟩
  | @inward i row j lk tag eq =>
    let u := s.put 2 (row 0)
    have ne : s.reg 0 ≠ s.reg 8 := by simp [a,nil]
    have neg : u.reg 2 ≠ u.reg 8 := by simp +decide [u,Store.put,nil,tag]
    have rd := rRead_runs u 0 3 0 (show u.reg 0 = .ptr i by simp +decide [u,Store.put,a]) lk
    refine ⟨_,(ifEq_false ne (Routine.seq_runs 8 (rRead_runs s 0 0 2 a lk)
      (ifEq_false neg rd))).mono (by decide) ?_,⟨rfl,?_⟩,by simp [Store.put,eq]⟩
    · simp [u,Store.size,Store.put]
    intro k k0 k2
    simp [Store.put,u,k0,k2]
  | @outer S V G loc xs r p i row lk tag src path hit guard cap =>
    let u := s.put 2 (row 0)
    let v := u.put 0 (row 2)
    have ne : s.reg 0 ≠ s.reg 8 := by simp [a,nil]
    have pos : u.reg 2 = u.reg 8 := by simp +decide [u,Store.put,nil,tag]
    obtain ⟨t,go,keep,ret⟩ := seek10_runs (s:=v) path (by simp [v,Store.put,src])
      (by simp +decide [v,u,Store.put,nil]) hit guard
    have rd := rRead_runs u 0 2 0 (show u.reg 0 = .ptr i by simp +decide [u,Store.put,a]) lk
    refine ⟨t,(ifEq_false ne (Routine.seq_runs 8 (rRead_runs s 0 0 2 a lk)
      (ifEq_true pos (Routine.seq_runs 8 rd go)))).mono (by omega) ?_,⟨keep.1,?_⟩,ret⟩
    · simp [v,u,Store.size,Store.put]
    intro k k0 k2
    simp [keep.2 k k0 k2,v,u,Store.put,k0,k2]

def locateGuardWindowRoutine : Routine 16 10 :=
  .seq 8 (rClear 8) (.seq 8 (one false) (.seq 8 (rCopy 0 7)
    (.seq 8 (rCopy 6 0) (.seq 8 (one true) (rRead 9 7 5)))))

/-- The removal directory owns a finite tape of directed pairs. -/
structure Damage where
  C : Set Point
  mono : Set.InjOn Prod.fst C
  removed : Point
  incident : Finset Edge
  lost : Finset Point
  partner : Point → Edge
  get : Edge → Bool → Option Edge
  edges : ∀ e ∈ incident, Adjacent C e.1 e.2
  touch : ∀ e ∈ incident, e.1 = removed ∨ e.2 = removed
  bounded : lost.card ≤ 4

def Damage.bridges (a : Damage) := damaged a.incident a.lost a.partner
def Damage.pairs (a : Damage) := records a.bridges a.get

theorem Damage.small (a : Damage) : a.bridges.card ≤ 6 ∧ a.pairs.card ≤ 12 := by
  have h : a.bridges.card ≤ 6 := damaged_card a.mono a.removed a.edges a.touch a.bounded a.partner
  exact ⟨h,(records_card _ _).trans (by omega)⟩

theorem locateGuardWindowRoutine_runs {s : Mem} {l r : Word} {dir : ℕ} {row}
    (left : Incident s.heap false (s.reg 0) l) (right : Incident s.heap true (s.reg 6) r)
    (root : s.reg 9 = .ptr dir) (lk : s.heap.lookup dir = some row) :
    ∃ t, locateGuardWindowRoutine.Runs s t 215 s.size ∧ t.heap = s.heap ∧
      t.reg 7 = l ∧ t.reg 0 = r ∧ t.reg 5 = row 7 ∧ t.reg 1 = s.reg 1 ∧ t.reg 9 = s.reg 9 := by
  let a := s.put 8 .nil
  obtain ⟨u,x,k,p⟩ := one_runs (s:=a) (by simp [a,Store.put])
    (show Incident a.heap false (a.reg 0) l by simpa +decide [a,Store.put] using left)
  let b := u.put 7 (u.reg 0)
  let c := b.put 0 (b.reg 6)
  have port (i : Fin 16) (i0 : i ≠ 0) (i2 : i ≠ 2) (i7 : i ≠ 7) :
      c.reg i = a.reg i := by simp [c,b,Store.put,i0,i7,k.2 i i0 i2]
  have hc : c.heap = s.heap := k.1
  obtain ⟨v,y,j,q⟩ := one_runs (s:=c) ((port 8 (by decide) (by decide) (by decide)).trans
    (by simp [a,Store.put])) (show Incident c.heap true (c.reg 0) r by
      rw [hc,show c.reg 0 = s.reg 6 by
        simp +decide [c,b,Store.put,k.2 6 (by decide) (by decide),a]];exact right)
  have hv : v.heap = s.heap := j.1.trans hc
  have same (i : Fin 16) (i0 : i ≠ 0) (i2 : i ≠ 2) (i7 : i ≠ 7) (i8 : i ≠ 8) :
      v.reg i = s.reg i := by rw [j.2 i i0 i2,port i i0 i2 i7];simp [a,Store.put,i8]
  have rd := rRead_runs v 9 7 5 ((same 9 (by decide) (by decide) (by decide) (by decide)).trans root)
    (hv.symm ▸ lk : v.heap.lookup dir = some row)
  have run := Routine.seq_runs 8 (rClear_runs s 8) (Routine.seq_runs 8 x
    (Routine.seq_runs 8 (rCopy_runs u 0 7) (Routine.seq_runs 8 (rCopy_runs b 6 0)
    (Routine.seq_runs 8 y rd))))
  refine ⟨_,run.mono (by decide) ?_,hv,?_,by simp +decide [Store.put,q],by simp [Store.put],
    ?_,?_⟩
  · simp [Store.size,hv,b,Store.put,k.1,a,c]
  · simp +decide [Store.put,j.2 7 (by decide) (by decide),c,b,p]
  all_goals simp +decide [Store.put];apply same <;> decide

end DCH.Unified.Merger.GuardWindow
