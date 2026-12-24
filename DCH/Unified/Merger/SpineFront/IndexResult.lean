module
public import DCH.Unified.Merger.SpineFront.WashStage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f (low s) owned ext x a lo hi rows l r)

variable {dst : Heap} {vs : List Loc}
  (change : guardChange x a lo hi flip xs ext dst root vs)
variable {base g : Heap} {tab : IncidentTable} (live : ViewGraph x root base g tab)
  (ov : SpineOverlay x g h) {v : Loc}
open Crossing Sweep

def Cleared (x : Data) (lo p hi : Loc) (ids : List ℕ) (h : Heap) (i : ℕ) :=
  ∀ row, h.lookup i = some row → ∀ j : Fin 10, 4 ≤ j.val →
    ∀ n, Want x lo p hi ids n → row j ≠ .ptr n

def redact (mask : Masked) (u : IncidentRec) : IncidentRec :=
  let cut := fun j val => if mask u.addr j then none else val
  ⟨u.addr,cut 0 u.contactLeft,cut 1 u.contactRight,cut 2 u.sourceLeft,cut 3 u.sourceRight,
    cut 4 u.originLeftSite,cut 5 u.originRightSite,fun i => cut (Fin.natAdd 6 i) (u.hitSites i)⟩

theorem redact_row (mask : Masked) (u : IncidentRec) (j) :
    incidentRow (redact mask u) j = if mask u.addr j then .nil else incidentRow u j := by
  fin_cases j <;> simp +decide [redact,incidentRow,Fin.natAdd] <;> split <;> rfl

variable {k : Heap} {ws : Port → Word}
  (log : StageLog x root lo a.pivot hi flip tab ws dst k (ids rows))

include post live ov change log
theorem PostSlab.index_result (edit : PerturbedEdit I K b p xs J G flip)
    (mv : v ∈ x.all) (ok : active a.pivot flip v) :
    (∃ u : IncidentRec, u.addr = (tab v).addr ∧ k.lookup u.addr = some (incidentRow u)) ∧
    Cleared x lo a.pivot hi (ids rows) k (tab v).addr ∧
    (∀ j, damageMask x a.pivot flip tab ws (tab v).addr j →
      ∀ row, k.lookup (tab v).addr = some row → row j = .nil) := by
  obtain ⟨w,y,regs,row,bl,wash,ret,cover⟩ := log.events
  obtain ⟨q,rd,fields⟩ := bl.read _ _ (post.record_after change live ov edit mv ok)
  have off := (writes_off live (i:=(tab v).addr) (j:=0) ⟨_,mv,.inr ⟨rfl,by decide⟩⟩).1
  have final := (ret.same _ off.1 off.2).trans (wash.read _ _ rd)
  constructor
  · let mask := damageMask x a.pivot flip tab ws
    have eq : q = incidentRow (redact mask (tab v)) :=
      funext fun j => (fields j).trans (redact_row mask _ j).symm
    rw [eq] at final
    split at final
    · let m : Store R_win 10 := (⟨regs,y⟩ : State).extend (fun _ : Fin spare => .nil)
      have same : (windowBank m).reg = regs := by
        unfold m windowBank;rw [Store.base_extend]
      rw [←same,cleaned_incident] at final
      exact ⟨scrubIncident m (redact mask (tab v)),rfl,final⟩
    exact ⟨redact mask (tab v),rfl,final⟩
  constructor
  · intro r read j ge n want eq
    have sel := (cover n).mpr want
    have slot : j ∈ siteFields false := by fin_cases j <;> first | decide | contradiction
    obtain rfl := Option.some.inj (read.symm.trans final)
    split at eq
    · rw [cleaned,ite_eq_left slot,ArchivePath.clean] at eq
      split at eq
      · contradiction
      next miss => exact miss (eq.symm ▸ sel)
    next miss =>
      rw [fields] at eq
      split at eq
      · contradiction
      exact miss (coverage live mv ok ge eq sel)
  intro j hit r read
  obtain rfl := Option.some.inj (read.symm.trans final)
  have nil := (fields j).trans (ite_eq_left hit)
  split
  · simp [cleaned,ArchivePath.clean,nil]
  exact nil

end DCH.Unified.Merger.SpineFront
