module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecVacancies
import Mathlib.Tactic

/-! After blanking, every index cell exactly records the undamaged owners. The other six fields retain their prior interpretation. -/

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

structure Table (y : Data) (tab dst : IncidentTable) (os : List OwnerRec) (h : Heap) : Prop where
  addr : ∀ v, (dst v).addr = (tab v).addr
  left : ∀ v, (dst v).originLeftSite = (tab v).originLeftSite
  right : ∀ v, (dst v).originRightSite = (tab v).originRightSite
  hits : ∀ v, (dst v).hitSites = (tab v).hitSites
  read : ∀ v ∈ y.all, h.lookup (tab v).addr = some (incidentRow (dst v))
  exact_ : ∀ v ∈ y.all, Occupied os v (dst v)

variable (stk : Stock x y root h done_ a lo hi vs tab tab₀)
include stk

theorem Stock.loc (mv : v ∈ y.all) : ∃ r, done_.lookup v.addr = some r ∧ r 6 = .ptr (tab v).addr := by
  obtain ⟨_,_,_,mask,_,_,_,all⟩ := stk.trace
  obtain ⟨⟨⟨_,lk,ptr,_⟩,_⟩,same,_⟩ := all _ mv
  exact ⟨_,same.trans (mask.read lk),(compress_other (by decide)).trans ptr⟩

theorem Stock.indexed (mv : v ∈ y.all) (via : Via done_ v i) : i = (tab v).addr := by
  obtain ⟨_,lk,ptr⟩ := stk.loc mv
  obtain ⟨_,rd,p⟩ := via.loc
  cases Option.some.inj (lk.symm.trans rd)
  exact Word.ptr.inj (p.symm.trans ptr)

theorem Stock.not_deep (m : v ∈ y.all) : ¬Deep y (tab v).addr := by
  intro hit
  apply stk.off_index (ll:=none) (rr:=none) (stream:=[]) m
  simp only [Data.ids,List.mem_cons,List.mem_append]
  exact .inr (.inl (.inl (.inl (.inl hit.addr))))

include w
theorem Repaired.before_table :
    ∃ dst, Table y tab dst (vacancies x a.pivot) done_ := by
  obtain ⟨_,_,live,_⟩ := stk.valid
  obtain ⟨_,_,ws,packed,bl,snap,_,all⟩ := stk.trace
  let drop (v : Loc) := damageMask x a.pivot false tab₀ ws (tab v).addr
  let dst (v : Loc) := eraseSlots (drop v) (tab v)
  have fresh {v} (mv : v ∈ vs) : dst v = IncidentRec.blank (tab v).addr := by
    change eraseSlots (drop v) _ = _
    have eq (n : ℕ) (test : Fin 10 → Prop) :
        eraseSlots test (.blank n) = .blank n := by simp [eraseSlots,IncidentRec.blank]
    exact (congrArg (eraseSlots (drop v)) (stk.new v mv)).trans (eq ..)
  have split {v : Loc} (mv : v ∈ y.all) : v ∈ x.all ∧ v ≠ a.pivot ∨ v ∈ vs := by
    obtain ⟨d,m⟩ : ∃ d, v ∈ y.lane d :=
      (List.mem_append.mp mv).elim (fun k => ⟨false,k⟩) (fun k => ⟨true,k⟩)
    exact (w.parts m).imp (fun h => ⟨inAll h.1,h.2⟩) And.right
  refine ⟨dst,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro v mv
    obtain ⟨r,rd,fields⟩ := bl.read _ _ ((packed.keep (stk.not_deep mv)).trans (all v mv).1.record)
    rw [rd]
    apply congrArg some
    rcases split mv with ⟨m,_⟩|m
    · apply record_erased (rd:=fields)
      intro j hit
      rw [stk.old _ m] at hit
      obtain ⟨_,_,c,rfl,_⟩ := damaged_entry live snap m hit
      exact c.isLt
    rw [fresh m,incident_blank]
    funext j
    rw [fields]
    have nil := congrArg incidentRow (stk.new _ m)
    rw [incident_blank] at nil
    rw [nil]
    simp
  intro v mv
  rcases split mv with ⟨m,ne⟩|m
  · unfold dst drop
    rw [stk.old _ m]
    exact w.surviving live snap m ne
  rw [fresh m]
  intro c i
  have nil : occupant (IncidentRec.blank (tab v).addr) c = none := by fin_cases c <;> rfl
  rw [nil]
  constructor
  · intro e;contradiction
  rintro ⟨o,mo,key,addr⟩
  have mem := (vacancy_iff.mp mo).1
  have old : v ∈ x.all := key ▸ finger_mem live.graph mem c
  have found := (occupied_iff.mpr (live.owners v old) c i).mpr ⟨o,mem,key,addr⟩
  rw [←stk.old v old,stk.new v m,nil] at found
  contradiction

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
