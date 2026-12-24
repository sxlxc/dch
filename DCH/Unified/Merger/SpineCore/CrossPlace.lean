module
public import DCH.Unified.Merger.SpineCore.CrossOwner
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Cross
open Overlay Historical Seeding Axis DisjointCoreFront
open Set
variable {S T : Finset Point} {G K : Finset Shortcut} {τ : Params} {A I : Inputs}
  {x : Data} {g base h f : Heap} {r : ℕ} {tab : IncidentTable}
  {d : Bool} {c : Columns} {z : SiteData} {o : OwnerRec}

theorem cut_at {l h y : ℝ} {zs : List SiteData} (tiles : Tiles c l h zs)
    (pos : y ∈ Icc l h) (avoid : ∀ z ∈ zs, y ∉ Ioo (c.lo z) (c.hi z)) :
    ∃ pre post, zs = pre ++ post ∧ Tiles c l y pre ∧ Tiles c y h post := by
  induction tiles with
  | nil =>
    obtain rfl := pos.1.antisymm pos.2
    exact ⟨[],[],rfl,.nil,.nil⟩
  | @cons a b z us lo lt tail ih =>
    rcases pos.1.eq_or_lt with rfl|p
    · exact ⟨[],_,rfl,.nil,.cons lo lt tail⟩
    have lim : c.hi z ≤ y :=
      le_of_not_gt fun q => avoid z List.mem_cons_self ⟨lo.trans_lt p,q⟩
    obtain ⟨l,r,eq,u,v⟩ := ih ⟨lim,pos.2⟩ (fun _ m => avoid _ (.tail _ m))
    exact ⟨z::l,r,by rw [eq];rfl,.cons lo lt u,v⟩

theorem last_eq {l h : ℝ} {zs : List SiteData} (tiles : Tiles c l h zs) :
    ∀ z ∈ zs.getLast?, c.hi z = h := by
  induction tiles with
  | nil => simp
  | @cons _ _ z us _ _ tail ih =>
    cases us with
    | nil =>
      have eq : ∀ {a b}, Tiles c a b [] → a = b := by intro a b h;cases h;rfl
      simpa using eq tail
    | cons => simpa using ih

theorem first_eq {l h : ℝ} {zs : List SiteData} (tiles : Tiles c l h zs) :
    ∀ z ∈ zs.head?, c.lo z = l := by
  cases tiles with
  | nil => simp
  | cons lo => simpa using lo

theorem Model.place (m : Model τ A I x c) (w : Joint A d) :
    ∃ l h pre post, spine x = pre ++ post ∧ Tiles c l w.e.point.1 pre ∧
      Tiles c w.e.point.1 h post := by
  let p := (m.strip false).some
  refine ⟨_,_,cut_at (m.tiles p) (bounds p w) ?_⟩
  intro z mz pos
  have lt := m.band mz rfl _ pos
  have eq := w.common
  cases b : z.polarity <;> rw [b] at lt <;> cases d
  · exact lt.ne eq
  · exact lt.ne eq.symm
  · exact lt.ne eq.symm
  exact lt.ne eq

theorem Model.before (m : Model τ A I x c) {w : Joint A d} (mz : z ∈ spine x)
    (eq : c.hi z = w.e.point.1) : z.polarity = !d := by
  by_contra n
  have p : z.polarity = d := by cases d <;> simpa using n
  have low := m.band mz p
  have lt := m.shape.order.width _ mz
  rw [eq,←w.same] at low lt
  exact lt_asymm w.slope (Axis.at_end w.same.symm lt low)

theorem Model.after (m : Model τ A I x c) {w : Joint A d} (mz : z ∈ spine x)
    (eq : c.lo z = w.e.point.1) : z.polarity = d := by
  by_contra n
  have p : z.polarity = !d := by cases d <;> simpa using n
  have low := m.band mz p
  have lt := m.shape.order.width _ mz
  rw [Bool.not_not,eq,←w.same] at low
  rw [eq,←w.same] at lt
  exact lt_asymm w.slope (Axis.at_start w.same.symm lt low)

end Cross

end DCH.Unified.Merger.SpineCore.Init
