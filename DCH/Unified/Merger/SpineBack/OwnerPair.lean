module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineBack.OwnerSides
import Mathlib.Tactic

/-! Install a pair of owner pointers, preserving all fields of unrelated rows. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical
open Cross Axis Overlay Historical Seeding DisjointCoreFront
open FingerTree24Mut (Step)
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace Touch
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
  {z : SiteData} {o : OwnerRec} {p q : List SiteData} {high : Bool}
  {dst left right : Option ℕ} {s : Mem}

def patch (dst l r : Option ℕ) (h : Heap) :=
  updField (updField h dst 6 (optPtr l)) dst 7 (optPtr r)

def fixed (x : Data) (tab : IncidentTable) (h : Heap) (o : OwnerRec) :=
  ∃ row, h.lookup o.addr = some row ∧ row 6 = pick tab true o.addr .nil (spine x) ∧
    row 7 = pick tab false o.addr .nil (spine x)

def done_ (tab : IncidentTable) (high : Bool) (p : List SiteData) (z : SiteData)
    (q : List SiteData) (h : Heap) :=
  patch (target tab high z) (previous high p z) (next_ high z q) h

theorem update_pair (live : ViewGraph x r base g tab) (logic : BareLogical x I G u)
    (m : Model τ A I x c) (mask : Mask g h (schedule x))
    (sp : Split k h f) (links : SitesLinked x h)
    (seq : spine x = p ++ z::q) (high : Bool) :
    Final x g h (done_ tab high p z q h) ∧
    Split (done_ tab high p z q k) (done_ tab high p z q h) f ∧
    SitesLinked x (done_ tab high p z q h) ∧
    ∀ o ∈ owners x, (target tab high z = some o.addr ∨ fixed x tab h o) →
      fixed x tab (done_ tab high p z q h) o := by
  have mz : z ∈ spine x := by simp [seq]
  have exists_ (w) (mw : w ∈ spine x) : w.addr ∈ g.keys := by
    obtain ⟨_,lk,_⟩ := Pin.siteView live mask mw
    rw [←mask.keys];exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  have l : Valid g (previous high p z) := by
    intro i e
    unfold previous at e
    split at e
    · cases Option.some.inj e;exact exists_ _ mz
    obtain ⟨v,vm,rfl⟩ := Option.map_eq_some_iff.mp e
    exact exists_ v (seq.symm ▸ List.mem_append_left _ (List.mem_of_getLast? vm))
  have n : Valid g (next_ high z q) := by
    intro i e
    unfold next_ at e
    split at e
    · obtain ⟨v,vm,rfl⟩ := Option.map_eq_some_iff.mp e
      exact exists_ v (seq.symm ▸ List.mem_append_right _ (.tail _ (List.mem_of_mem_head? vm)))
    cases Option.some.inj e;exact exists_ _ mz
  have first : Mask g (updField h (target tab high z) 6 (optPtr (previous high p z))) (schedule x) :=
    install mask (fun _ e => permit live (owned live.origin.choose_spec.1 mz e) true) l
  have both : Mask g (done_ tab high p z q h) (schedule x) :=
    install first (fun _ e => permit live (owned live.origin.choose_spec.1 mz e) false) n
  have off (i) (no : target tab high z ≠ some i) :
      (done_ tab high p z q h).lookup i = h.lookup i :=
    (updField_lookup_ne _ _ no).trans (updField_lookup_ne _ _ no)
  have away (i) (no : ¬Owned x i) := off i (fun e => no (owned live.origin.choose_spec.1 mz e))
  have safe := allowedView live mz high
  refine ⟨⟨both,away⟩,separate (separate sp mask safe _ _) first safe _ _,?_,?_⟩
  · intro us y vs eq
    have my : y ∈ spine x := by simp [eq]
    rw [away _ (fun hit => (outside live.graph hit).2.2.2 (List.mem_map_of_mem my))]
    exact links _ _ _ eq
  intro o mo step
  by_cases hit : target tab high z = some o.addr
  · obtain ⟨l,r⟩ := fields live.origin.choose_spec.1 logic m seq mo hit
    obtain ⟨site,ms,e⟩ := List.mem_filterMap.mp mo
    obtain ⟨_,rd,_⟩ := Cross.viewOwner live ms e
    obtain ⟨_,look,_⟩ := mask.read rd
    unfold fixed done_ patch
    rw [hit,l,r]
    exact ⟨_,updField_lookup_self _ _ (updField_lookup_self _ _ look),rfl,rfl⟩
  unfold fixed
  rw [off _ hit]
  exact step.resolve_left hit


end Touch
end DCH.Unified.Merger.SpineBack
