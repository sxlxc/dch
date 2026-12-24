module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LaneReleased
import Mathlib.Tactic

/-! An attempted shortening clears exactly the requested marked vertex. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)



open GraphRows (Raw)
variable {v : Loc} {word : Word} {g : Heap} {d : Bool} {w : SpineBack.Window}
  {name : Name} {row : TieBookWrapper.Row} {a'}

open PinCourse (Interval)
open Overlay Historical Set SpineCore.Init


open GraphRows
open DisjointCoreCreate.Relabel (loc)
variable {i : ℕ}


open Stationary (Tried Assessed)
open Shorten (Place)
open Excursion (release)
open SpineCore.Init.Ends
open Slab (clearWord retiredMark)

def retire (b d : Bool) (w : Word) :=
  if d = b then match w with
    | .ptr i => [i]
    | _ => []
  else []

variable {bank : Tip.Register} {k : Heap} {e : Bool}

theorem release_word (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mv : v ∈ job.data.lane d)
    (ok : Assessed job e bank) (step : Tried job e g ⟨bank,k⟩)
    (rd : g.lookup v.addr = some row)
    (old : row 7 = clearWord (retire b d (bank 5)) (optPtr v.shortcut) ∨ row 7 = .scalar 1) :
    ∃ s, k.lookup v.addr = some s ∧ (∀ j, j ≠ 7 → s j = row j) ∧
      (s 7 = (if release bank v then .nil else optPtr v.shortcut) ∨ s 7 = .scalar 1) := by
  rcases ok.seen.1 with miss|⟨i,hit⟩
  · have same : k = g := step.2.2.1 miss
    refine ⟨_,same.symm ▸ rd,fun _ _ => rfl,?_⟩
    rcases old with old|implicit_
    case inr => exact .inr implicit_
    left
    rw [old,ok.miss miss]
    cases hv : v.shortcut <;> simp [release,miss,clearWord,retire,optPtr,retiredMark]
  obtain ⟨z,l,r,w,mz,id,_,place,res⟩ := step.2.2.2 i hit
  obtain ⟨_,_,_,_,_,_,_,_,_,iff,flag,_⟩ := ok.hit i hit
  have flag : bank 5 = if Place.More job.data b z w then .nil else .ptr z.addr := by
    rw [←res.2.2.2.1,id]
    rw [←iff] at flag; exact flag
  have ptr : bank 1 = .ptr w.addr := res.2.1
  have rel : release bank v ↔ v = w := by
    constructor
    · intro h
      exact Indexing.address_inj job (inAll mv) (inAll place.live)
        (Word.ptr.inj (h.2.symm.trans ptr))
    intro eq
    subst v
    exact ⟨⟨_,hit,place.mark.trans (congrArg some id)⟩,ptr⟩
  have side (eq : v = w) : d = b := by
    subst v;exact (Indexing.loc_side job mv).symm.trans (Indexing.loc_side job place.live)
  have update : k = if Place.More job.data b z w then Shorten.installed g e z w else g :=
    res.2.2.2.2
  rw [flag] at old
  by_cases more : Place.More job.data b z w
  · rw [ite_eq_left more] at old update
    have orig : row 7 = optPtr v.shortcut ∨ row 7 = .scalar 1 := by
      rcases old with old|old
      · left;rw [old];cases v.shortcut <;> simp [clearWord,retire,optPtr,retiredMark]
      exact .inr old
    obtain ⟨t,mt₀,addr,lft,rgt⟩ := job.post.model.cuts _ _ mz
    have sep (j) (mj : j ∈ z.ids) : v.addr ≠ j := by
      intro eq
      apply (locator_off (surviving_shadow actual edit b) mv (List.Subset.refl _)).1
      exact List.mem_flatMap.mpr ⟨_,mt₀,by simpa [Cut.ids,addr,lft,rgt,eq] using mj⟩
    have prior : (updField (g.insert (tip e z).cache (cutPointRow w.point))
        (some z.addr) (Shorten.nearField e) (.ptr w.cache)).lookup v.addr = some row := by
      rw [updField_lookup_ne _ _ (mt Option.some.inj (sep _ List.mem_cons_self).symm),
        Finmap.lookup_insert_of_ne _ (sep (tip e z).cache (by cases e <;> simp [Cut.ids,tip])),rd]
    obtain ⟨_,lk,eq⟩ := SpineFront.read_update prior (some w.addr) 7 .nil
    rw [update]
    refine ⟨_,lk,fun j n => by simp [eq,n],?_⟩
    have same : w.addr = v.addr ↔ v = w :=
      ⟨fun e => Indexing.address_inj job (inAll mv) (inAll place.live) e.symm,fun e => e ▸ rfl⟩
    by_cases test : v = w
    · left;rw [ite_eq_left (rel.mpr test)];simp [eq,test]
    simpa [eq,same,rel,test] using orig
  rw [ite_eq_right more] at old update
  rw [update]
  refine ⟨_,rd,fun _ _ => rfl,?_⟩
  rcases old with old|implicit_
  case inr => exact .inr implicit_
  left
  rw [old,rel]
  by_cases eq : v = w
  · have sd := side eq
    subst v
    simp [retire,sd,place.mark,clearWord,optPtr,retiredMark]
  rw [ite_eq_right eq]
  by_cases sd : d = b
  · subst d
    have no : v.shortcut ≠ some z.addr := fun e => more ⟨_,mv,e,eq⟩
    cases h : v.shortcut <;> simp [retire,optPtr,clearWord,retiredMark]
    exact fun eq => no (h.trans (congrArg some eq))
  cases v.shortcut <;> simp [retire,sd,clearWord,optPtr,retiredMark]

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
