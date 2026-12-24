module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FourEdges
import Mathlib.Tactic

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
namespace FourHits
open Overlay Historical DisjointCoreCreate
open DisjointCoreCreate.Capacity (on_support_disjoint rays second_height)
open HitBalance (Edge edge slots)
open Exchange (inside Record)
open SpineCore.Seek (recorded row_of)
open GuardIndex (selected_mem)
variable {S T : Finset Point} {G K : Finset Shortcut} {τ : Params} {ss us : List SiteData}
  {x : Data} {I J : Inputs} {d : Bool}
  {e : HitBalance.Edge} {l r : Loc} {a : SiteData} {b : BoundRec}
local notation "Cert" => PointCertificate S T G

theorem first_record {p q : SiteEnd S T G} {tab : CandidateTable S}
    (s : Sites tab p q) {u : Record tab T G}
    (m : u ∈ inside s) : u.lo ∈ p::s.records := by
  induction s with
  | done => contradiction
  | step cell _ ih =>
    cases cell with
    | forward =>
      rcases List.mem_cons.mp m with rfl|m
      · exact List.mem_cons_self
      exact .tail _ (ih m)
    | reverse => exact .tail _ (ih m)

theorem selected_from {e : SiteEnd S T G} {Q : Finset Cert} {X : Finset (EdgeEquality S T G)}
    {hi : Bool} (record : e ∈ GuardIndex.ends Q X)
    (matches_ : b.matches τ hi e) (k : b.kind = .established) :
    ∃ c ∈ Q, b.matches τ hi (.selected c) := by
  cases e with
  | selected c => exact ⟨c,selected_mem record,matches_⟩
  | equality =>
    have bad : b.kind = .equality := matches_.1
    rw [k] at bad;contradiction

theorem selected (c : BareCertificate τ J x)
    (P : History.Pair τ (J.side (!d)).toFinset (J.side d).toFinset
      (x.family τ d) (x.family τ (!d)) (History.plain x (!d)) (History.plain x d))
    (present : ∀ z ∈ x.archive (!d), z.owner = none → z ∈ History.plain x (!d)) :
    Selected τ (x.archive (!d)) P.archive.certs := by
  intro z mem hi k
  have no := DisjointCore.Origins.ordinary c mem (high:=hi) ⟨k,rfl⟩
  obtain ⟨t,mt,corr⟩ := row_of P.ordinary (present _ mem no)
  cases hi
  · exact selected_from ((P.archive.index _).mpr (first_record P.archive mt)) corr.low k
  exact selected_from ((P.archive.index _).mpr
    (List.mem_cons_of_mem _ (recorded P.archive mt))) corr.high k

theorem origins (c : BareCertificate τ J x) (pad : TieBookWrapper.Padded I J)
    (site : x.SiteIndex) (d : Bool) : Origins τ (x.archive d) := by
  intro hi a ma ka b mb kb eq
  have lane {v : SiteData} (m : v ∈ x.archive d) (kind : (v.endAt hi).kind = .established) :
      (v.endAt hi).vertex ∈ x.lane d := by
    have no := DisjointCore.Origins.ordinary c m (high:=hi) ⟨kind,rfl⟩
    obtain ⟨l,r,e,lo,up⟩ := site.span d v m no
    rw [e]
    cases hi
    · rw [List.append_assoc]
      exact List.mem_append_right _ (List.mem_of_head? lo)
    exact List.mem_append_left _ (List.mem_of_getLast? up)
  have nd : ((x.lane d).map (Loc.eval τ)).Nodup := by
    rw [(c.directions d).source,pad.legal.side_canonical]
    exact (upperChain_increasing _).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  have same := List.inj_on_of_nodup_map nd (lane ma ka) (lane mb kb) eq
  exact DisjointCore.Origins.lane d pad c hi _ _ ma ⟨ka,same⟩ _ mb ⟨kb,rfl⟩

theorem capacity (c : BareCertificate τ J x) (pad : TieBookWrapper.Padded I J)
    (site : x.SiteIndex) (simple : ∀ d, (x.archive d).Nodup)
    (present : ∀ d, ∀ z ∈ x.archive d, z.owner = none → z ∈ History.plain x d)
    (pair : ∀ d, History.Paired τ J x d) : Indexing.Bounded x := by
  intro d
  obtain ⟨P⟩ := pair d
  exact bounded pad.legal (c.directions d) (simple _) (origins c pad site _)
    P.archive.apart (selected c P (present _))

end FourHits

end DCH.Unified.Merger.PhysMergerFinal.Finish
