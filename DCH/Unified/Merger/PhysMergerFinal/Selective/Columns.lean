module
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Start
public import DCH.Unified.Merger.DisjointCoreWindow.HistoricalWindow
public import DCH.Merger.ReestablishAnchorCharge
import Mathlib.Tactic

/-! The two equality endpoints bound every ordinary archive column. Existing spacing therefore bounds its clipped vertices. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Selective
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}
  {w : SpineBack.Window}
open Pin
variable {s y : Machine} {v : Loc} {z : SiteData} {vs more : List Loc} {zs l post : List SiteData}

open Set Overlay Historical Exchange GuardIndex
open DisjointCoreWindow.History (Corresponds)

variable {S T : Finset Point} {H K : Finset Shortcut} {table : CandidateTable S}
  {p q : SiteEnd S T H} {Q : Finset (PointCertificate S T H)}
  {X : Finset (EdgeEquality S T H)} {e f : EdgeEquality S T H} {i j : EdgeEquality T S K}

theorem columns (strip : Strip e f i j) (sites : Sites table p q)
    (space : SpliceView.SpacedOn T H (fields Q X) (reverseZone T S K))
    (apart : (Q : Set (PointCertificate S T H)).PairwiseDisjoint PointCertificate.interval)
    (left : e.point.1 ≤ p.point.1) (right : q.point.1 ≤ f.point.1)
    (index_ : ∀ a ∈ p::sites.records, a ∈ GuardIndex.ends Q X)
    (aligned : List.Forall₂ (Corresponds τ) (Exchange.inside sites) zs)
    (ref : Reflects τ S T H zs c) (mz : z ∈ zs) :
    DCH.Merger.closedColumns (UpperChain (discretize T H)) (c.lo z) (c.hi z) ≤ 16 := by
  induction sites generalizing zs with
  | done => cases aligned; contradiction
  | @step a b r cell tail ih =>
    have low := left.trans cell.width.le
    have keys : ∀ u ∈ b::tail.records, u ∈ GuardIndex.ends Q X :=
      fun _ m => index_ _ (List.mem_cons_of_mem _ m)
    cases cell with
    | reverse => exact ih low right keys aligned ref mz
    | forward a b arc _ _ =>
      rw [Exchange.inside] at aligned
      cases aligned with
      | cons hd rest =>
        rcases List.mem_cons.mp mz with rfl|mz
        · obtain ⟨lo,hi⟩ := ref _ List.mem_cons_self _ _ hd.low hd.high
          have model := strip.forward.restrict left (tail.order.trans right)
          exact anchor_columns arc model strip.gp strip.dis strip.back strip.front
            (index_ a List.mem_cons_self) (keys b List.mem_cons_self) apart space lo.ge hi.le
        exact ih low right keys rest (fun _ n => ref _ (List.mem_cons_of_mem _ n)) mz

theorem pair_columns {ss us : List SiteData}
    (P : History.Pair τ S T H K ss us) (space : ArchiveSpacing τ S T H ss)
    (ref : Reflects τ S T H ss c) (mz : z ∈ ss) :
    DCH.Merger.closedColumns (UpperChain (discretize T H)) (c.lo z) (c.hi z) ≤ 16 := by
  have fw := space.on_sites P.strip P.range P.archive (by
    rw [← names_inside]
    simp only [SiteEnd.names,List.toFinset_nil,Finset.union_empty]
    exact names_origins (P.ordinary.imp fun _ _ m => m.low))
  have gap : SpliceView.SpacedOn T H (fields P.archive.certs P.archive.equalities)
      (reverseZone T S K) := by
    rintro a va b vb c vc d vd k vk ab bc cd dk zone ⟨p,mp,l⟩ ⟨q,mq,r⟩
    have bounded (v) (m : v ∈ fields P.archive.certs P.archive.equalities) :
        v.1 ∈ Icc P.e.point.1 P.f.point.1 :=
      P.archive.schedule.bounded v (P.archive.marker_fields.symm ▸ m)
    have range := Icc_subset_Icc ((bounded p mp).1.trans l) (r.trans (bounded q mq).2)
    exact fw a va b vb c vc d vd k vk ab bc cd dk
      (fun _ m => (P.strip.strict (range m) (zone m)).le) ⟨_,mp,l⟩ ⟨_,mq,r⟩
  exact columns P.strip P.archive gap P.archive.apart le_rfl le_rfl
    (fun _ n => (P.archive.index _).mpr n) P.ordinary ref mz

theorem clipped (cert : Certificate τ A x) (m : Cross.Model τ A I x c) (p : History.Paired τ A x d)
    (mz : z ∈ spine x) (diff : d ≠ z.polarity) :
    DCH.Merger.closedColumns (UpperChain (discretize (A.side d).toFinset (x.family τ d)))
      (c.lo z) (c.hi z) ≤ 16 := by
  obtain ⟨P⟩ := p
  have space := (cert.directions (!d)).spaced
  rw [Bool.not_not] at space
  unfold ArchiveSpacing at space
  rw [←DisjointCoreWindow.History.plain_origins] at space
  apply pair_columns P space (m.shape.bounds d)
  rw [←m.shape.streams]
  have pol : z.polarity = !d := by cases d <;> cases e : z.polarity <;> simp_all
  simp [mz,pol]

end DCH.Unified.Merger.PhysMergerFinal.Selective
