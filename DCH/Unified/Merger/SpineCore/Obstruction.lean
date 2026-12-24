module
public import DCH.Unified.Merger.SpineCore.Boundary
public import DCH.Unified.Merger.PhysMergerStep.Singleton
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical Exchange Seeding DisjointCoreWindow
open DCH.JoinDelete.Physical (Directory)

variable {I J : Inputs} {D : Directory} {u : Name} {x : Data} {τ : Params}
  {r k : ℕ} {g : Heap}

private theorem paired_mem {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    {b : β} (rel : List.Forall₂ R as bs) (m : b ∈ bs) : ∃ a ∈ as, R a b := by
  induction rel with
  | nil => cases m
  | cons h _ ih =>
    rcases List.mem_cons.mp m with rfl|t
    · exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨a,n,p⟩ := ih t
    exact ⟨a,List.mem_cons_of_mem _ n,p⟩

/-- Every physical equality high endpoint has a geometric interpretation
in a held segment, including the empty two-equality payloads. -/
theorem equality_end (cert : Certificate τ J x) (ok : J.Legal) (d : Bool)
    {z : SiteData} (mem : z ∈ History.plain x d) (kind : z.hi.kind = .equality) :
    ∃ a, EndsAt τ (J.side d).toFinset (J.side (!d)).toFinset (x.family τ (!d)) z a := by
  obtain ⟨_,_,al⟩ := History.realize (cert.directions d).archive (ok.side_canonical (!d))
  obtain ⟨row,m,h⟩ := paired_mem al mem
  obtain ⟨seg,_,ms⟩ := List.mem_flatMap.mp m
  have high := h.high
  cases eq : row.hi with
  | equality e => exact ⟨_,seg,row,ms,h,e,eq,rfl⟩
  | selected c =>
    rw [eq] at high
    exact nomatch kind.symm.trans high.1

/-- A necessary consequence of a total left link. This even allows an
endpoint anywhere up to the right bridge contact. -/
def LeftCoverage (τ : Params) (J : Inputs) (x : Data) :=
  ∀ s ∈ x.both, ∀ o ∈ s.owner, EndsBy τ J x (!o.left.side) (o.right.eval τ).1

theorem no_total_left (logic : Logical x I ∅ u) :
    ¬ ∀ᶠ τ in levels, LeftCoverage τ (painted τ I ∅) x := by
  intro all
  obtain ⟨τ,⟨d,s,m,o,n,_,_,miss⟩,cover⟩ := ((boundary_owner logic).and all).exists
  have both : s ∈ x.both := by
    cases d
    · exact List.mem_append_left _ m
    exact List.mem_append_right _ m
  exact miss _ (cover s both o n)

theorem core_boundary (rep : CoreRep D r I ∅ u k g) :
    ∃ x h tab, LiveGraph x r h g tab ∧ Logical x I ∅ u ∧
      (∀ᶠ τ in levels, BoundaryOwner τ (painted τ I ∅) x) ∧
      ¬ ∀ᶠ τ in levels, LeftCoverage τ (painted τ I ∅) x := by
  obtain ⟨x,h,tab,live,logic,_⟩ := rep.layout
  exact ⟨x,h,tab,live,logic,boundary_owner logic,no_total_left logic⟩

/-- The obstruction occurs on an actual legal creation with empty packets. -/
theorem empty_creation :
    ∃ (D : Directory) (s t : Store R_core 10), ∃ r u k g w,
      DisjointCoreCreate.createCoreRoutine.Runs s t w
        (DisjointCoreCreate.C_create * volume ⟨[],[]⟩ + s.heap.keys.card) ∧
      CoreRep D r ⟨[],[]⟩ ∅ u k g ∧
      ∀ x, Logical x ⟨[],[]⟩ ∅ u →
        ¬ ∀ᶠ τ in levels, LeftCoverage τ (painted τ ⟨[],[]⟩ ∅) x := by
  let D : Directory := ⟨fun _ => 0,fun _ => 0,fun _ => none⟩
  let s : Store R_core 10 := ⟨fun _ => .nil,∅⟩
  obtain ⟨t,r,u,k,g,w,run,_,rep,_⟩ := DisjointCoreCreate.createCore_runs D ⟨[],[]⟩ s ∅ [] []
    (PhysMergerStep.single_legal (0,0)).2.2 rfl (by simp [DirStored10,Inputs.points])
    rfl rfl (by simp) (by simp)
  exact ⟨D,s,t,r,u,k,g,w,run,rep,fun _ => no_total_left⟩

end DCH.Unified.Merger.SpineCore
