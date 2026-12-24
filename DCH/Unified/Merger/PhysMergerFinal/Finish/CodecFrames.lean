module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecInserted
import Mathlib.Tactic

/-! The hull splice changes only the root and hull locators. Bridge relocation changes only the incident records and the designated owner rows. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


open ArchivePath TaggedLane Crossing
variable {tab₀ : IncidentTable} {base outer : Heap} {col : Fin 4} {j : Fin 10}
  {os : List OwnerRec} {ws : Port → Word}

variable {reg : Fin WSlate → Word} {z₀ : Refit} {opt : Option Refit} {current : Heap}
  {seat : IncidentTable} {new_ : OwnerRec}

open TieBookWrapper (values delivered)
variable (pro : Candidate D root I J K G u u' p x y done_ q ll rr win stream)

include pro in
theorem Candidate.edges (edge : Hull.Edge) (m : edge ∈ win.edges (values D J G u') (delivered I J p)) :
    edge.1 ∈ y.all.map Loc.addr ∧ edge.2 ∈ y.all.map Loc.addr := by
  have sub := List.map_subset (f:=Loc.addr) pro.rim.1
  obtain ⟨_,_,span⟩ := pro.rim.2.2.2.1
  have left := List.mem_map_of_mem (f:=Prod.fst) m
  have right := List.mem_map_of_mem (f:=Prod.snd) m
  rw [Hull.Window.edges,(Hull.ends ..).1] at left
  rw [Hull.Window.edges,(Hull.ends ..).2] at right
  apply And.intro <;> apply sub <;> rw [span] <;> simp at left right ⊢ <;> tauto

include pro in
theorem Candidate.sew_free (off : i ∉ y.all.map Loc.addr) :
    (Hull.sew q (win.edges (values D J G u') (delivered I J p))).lookup i = q.lookup i := by
  have safe : ∀ e ∈ win.edges (values D J G u') (delivered I J p), i ≠ e.1 ∧ i ≠ e.2 :=
    fun _ m => ⟨fun eq => off (eq.symm ▸ (pro.edges _ m).1),
      fun eq => off (eq.symm ▸ (pro.edges _ m).2)⟩
  clear pro
  generalize win.edges (values D J G u') (delivered I J p) = es at *
  induction es generalizing q with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨l,r⟩ := safe _ List.mem_cons_self
    rw [Hull.sew,List.foldl_cons,←Hull.sew,ih (q:=Hull.stitch q e) (fun _ m => safe _ (.tail _ m)),Hull.stitch,
      updField_lookup_ne _ _ (mt Option.some.inj r.symm),updField_lookup_ne _ _ (mt Option.some.inj l.symm)]

include pro in
theorem Candidate.outside (off : i ∉ y.all.map Loc.addr) (away : i ≠ root) :
    (finalHeap win D I J G u' p q).lookup i = (dressed ll rr done_).lookup i := by
  have ne : win.root ≠ i := by rw [pro.rootAt];exact away.symm
  rw [finalHeap,Hull.Window.heap,updField_lookup_ne _ _ (mt Option.some.inj ne),
    pro.sew_free off,pro.mask.keep (fun m => off m.addr)]

variable (stk : Stock x y root h done_ a lo hi vs tab tab₀)
include stk

theorem Stock.index_ip (m : v ∈ y.all) :
    (tab v).addr ≠ root ∧ (tab v).addr ∉ y.all.map Loc.addr := by
  have off := stk.off_index (ll:=none) (rr:=none) (stream:=[]) m
  simp only [Data.ids,List.mem_cons,List.mem_append,not_or] at off
  exact ⟨off.1,off.2.1.1.1.1⟩

theorem Stock.away_plan (plan : Planned x y J G a.pivot d reg k done_ opt)
    (off : ∀ v ∈ y.all, i ≠ (tab v).addr)
    (owner : ∀ o ∈ DisjointCoreFront.owners x, i ≠ o.addr) :
    (Applied current opt).lookup i = current.lookup i := by
  cases opt with
  | none => rfl
  | some z =>
    obtain ⟨_,paths,good,l,r,item,_,_,_,hit,_⟩ := plan
    have mo : z.old ∈ byContact x a.pivot d := by rw [good];simp
    have old := List.mem_toFinset.mp (Finset.mem_filter.mp mo).1
    obtain ⟨spec,ll',rr'⟩ := hit.spec
    have all : [z.l,z.r,z.old.leftSrc,z.old.rightSrc] ⊆ y.all := by
      rw [←ll',←rr'];exact spec.members
    simp only [List.cons_subset,List.nil_subset,and_true] at all
    obtain ⟨left,right,src,dst⟩ := all
    have pos (j) (w : Loc) (m : w ∈ y.all) (p : Via done_ w j) : some j ≠ some i :=
      mt Option.some.inj (by rw [stk.indexed m p];exact (off _ m).symm)
    simp only [Applied,Refit.retie,updField_lookup_ne _ _ (mt Option.some.inj (owner _ old).symm),
      updField_lookup_ne _ _ (pos _ _ left paths.left),updField_lookup_ne _ _ (pos _ _ right paths.right),
      updField_lookup_ne _ _ (pos _ _ src paths.before),updField_lookup_ne _ _ (pos _ _ dst paths.after)]

include w
theorem Repaired.stable (sub : i ∈ (Codec.candidate x y ll rr stream).ids root)
    (owner : ∀ o ∈ DisjointCoreFront.owners x, i ≠ o.addr) :
    (dressed ll rr done_).lookup i = done_.lookup i := by
  obtain ⟨_,_,l,r'⟩ := w.prior
  have off : ∀ v ∈ y.all, i ≠ (tab v).addr := fun v m eq => stk.off_index (ll:=ll) (rr:=rr) (stream:=stream) (v:=v) m (eq ▸ sub)
  rw [dressed,stk.away_plan r' off owner,stk.away_plan l off owner]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
