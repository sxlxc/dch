module
public import DCH.Unified.Merger.DisjointCoreFront.ShadowColors
public import DCH.Unified.Merger.DisjointCoreFront.Probe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore CertRefine
open DCH.Unified.JoinDelete (optPtr)
open Filter PerturbCmp Shadow
open scoped Classical

variable {x : Data} {b : Bool} {r : ℕ} {h f g : TieBookWrapper.Heap} {z : SiteData}

theorem inspect_cast {m n : ℕ} (len : m = n) (c : ProtectedColoring m) (i : ℕ) :
    (len ▸ c : ProtectedColoring n).inspect i = c.inspect i := by subst n;rfl

def FacingColors (t : Params) (J : Inputs) (x : Data) (b : Bool) (z : SiteData)
    (rows : List (SiteInput (J.side b).toFinset)) (red blue : Option Point) : Prop :=
  (z.owner.isSome ∧ rows = [] ∧ red = none ∧ blue = none) ∨
  ∃ a d : SiteEnd (J.side b).toFinset (J.side (!b)).toFinset (x.family t (!b)),
    z.lo.matches t false a ∧ z.hi.matches t true d ∧ red = a.redExit ∧ blue = d.blueExit

private theorem fromBlock {t : Params} {J : Inputs}
    {tab : CandidateTable (J.side b).toFinset}
    {a d : SiteEnd (J.side b).toFinset (J.side (!b)).toFinset (x.family t (!b))}
    {ss : List SiteData} (hs : HeldSites tab a d) (al : aligned t hs ss) (m : z ∈ ss) :
    ∃ rows red blue, FacingColors t J x b z rows red blue ∧
      rows.map SiteInput.p = z.inner.map (Loc.eval t) ∧
      rows.Pairwise (fun u v => u.p.1 < v.p.1) := by
  induction hs generalizing ss with
  | done => change ss = [] at al; simp [al] at m
  | @step p q _ cell _ ih =>
    cases ss with
    | nil => contradiction
    | cons w ss =>
      obtain ⟨lo,hi,eq,rest⟩ := al
      rcases List.mem_cons.mp m with rfl|m
      · cases cell with
        | payload a => exact ⟨_,_,_,.inr ⟨p,q,lo,hi,rfl,rfl⟩,eq.symm,a.valid.1.ordered⟩
        | joined l r _ _ _ _ rows =>
          exact ⟨_,_,_,.inr ⟨.selected l,.selected r,lo,hi,rfl,rfl⟩,eq.symm,rows.ordered⟩
      exact ih rest m

private theorem extractColors {t : Params} {J : Inputs} (cert : Certificate t J x)
    (mem : z ∈ x.archive b) :
    ∃ rows red blue, FacingColors t J x b z rows red blue ∧
      rows.map SiteInput.p = z.inner.map (Loc.eval t) ∧
      rows.Pairwise (fun u v => u.p.1 < v.p.1) := by
  cases e : z.owner with
  | some o =>
    have nil := ((cert.directions b).crossings _ mem _ e).1
    exact ⟨[],none,none,.inl ⟨by simp [e],rfl,rfl,rfl⟩,by simp [nil],.nil⟩
  | none =>
    obtain ⟨_,_,gs,_,eq,al⟩ := (cert.directions b).archive
    have m : z ∈ gs.flatten := eq.symm ▸ List.mem_filter.mpr ⟨Data.mem_serial.mpr mem,by simp [e]⟩
    obtain ⟨ss,n,m⟩ := List.mem_flatten.mp m
    have pick {α β : Type} {R : α → β → Prop} {xs ys} {y : β}
        (h : List.Forall₂ R xs ys) (mem : y ∈ ys) : ∃ x, R x y := by
      induction h with
      | nil => contradiction
      | cons a _ ih =>
        rcases List.mem_cons.mp mem with rfl|k
        · exact ⟨_,a⟩
        exact ih k
    obtain ⟨p,a,_⟩ := pick al n
    exact fromBlock p.cells a m

/-- All resident cells, including the empty crossing headers, have a
geometric coloring realized by the physical shadow oracle. -/
theorem shadowOracle_agrees_siteColors {k tab I H u} (live : LiveGraph x r h k tab)
    (logic : Logical x I H u) (mem : z ∈ x.archive b) (part : TieBookWrapper.Split g k f) :
    ∀ᶠ t in levels, ∃ rows red blue, ∃ c : ProtectedColoring z.entries.length,
      FacingColors t (painted t I H) x b z rows red blue ∧
      rows.map SiteInput.p = z.inner.map (Loc.eval t) ∧
      (∀ i (hi : i < rows.length), c.inspect (i+1) =
        (decide (siteRed red rows[i]),decide (siteBlue blue rows[i]))) ∧
      inspects (x.lane b) z c ∧
      ∃ rest, TieBookWrapper.Split g z.storage rest ∧
        SplitterIO.Oracle shadowOracle coreOracleCost rest (lineWord (facingLine z.lo))
          (lineWord (facingLine z.hi)) z.entries c := by
  let lane := x.lane b
  have all : ∀ᶠ t in levels, ∀ i : Fin lane.length,
      Accurate false lane[i] lane[i.val+1]? z.lo t ∧
      Accurate true lane[i] (lane.take i.val).getLast? z.hi t := by
    apply eventually_all.mpr
    exact fun i => (accurate_eventually ..).and (accurate_eventually ..)
  filter_upwards [all,logic.geometry] with t ready geom
  obtain ⟨pad,cert,_⟩ := geom
  have src := (cert.directions b).source
  have chain : ChainAt lane t ((painted t I H).side b).toFinset :=
    ⟨src.trans (pad.legal.side_canonical b),congrArg List.toFinset src⟩
  obtain ⟨rows,redExit,blueExit,ends,items,ord⟩ := extractColors cert mem
  obtain ⟨c,bits⟩ := site_coloring rows ord redExit blueExit
  have hlen := congrArg List.length items
  simp only [List.length_map] at hlen
  have len : rows.length = z.entries.length := by
    simp [SiteData.entries,((live.graph.resident b).trees z mem).2.1,hlen]
  have checks : inspects lane z (len ▸ c) := by
    intro i
    have ix : i.val < rows.length := len.symm ▸ i.isLt
    have ii : i.val < z.inner.length := by omega
    have same : rows[i.val].p = z.inner[i.val].eval t := by
      have atKey := congrArg (fun l : List Point => l[i.val]?) items
      simpa [List.getElem?_map,ix,ii] using atKey
    rcases ends with ⟨_,rfl,_⟩|⟨a,d,lo,hi,rfl,rfl⟩
    · contradiction
    obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp
      (((live.graph.resident b).trees z mem).1.subset (List.getElem_mem ii))
    have adj : ShadowNeighbors lane z.inner[i.val] lane[j+1]? (lane.take j).getLast? :=
      ⟨j,hj,eq,rfl,rfl⟩
    obtain ⟨red,blue⟩ := ready ⟨j,hj⟩
    change Accurate false (x.lane b)[j] _ _ _ at red
    change Accurate true (x.lane b)[j] _ _ _ at blue
    rw [eq] at red blue
    refine ⟨_,_,_,?_,adj,?_⟩
    · change z.entries[i.val].2 = _
      simp [SiteData.entries]
    rw [inspect_cast,bits _ ix]
    exact (colors_at chain adj _ same red blue lo hi).symm
  obtain ⟨rest,sp,cache,loc,lines⟩ := separate_site live mem part
  refine ⟨rows,redExit,blueExit,_,ends,items,?_,checks,rest,sp,site_oracle live.graph checks cache loc lines⟩
  intro i hi
  rw [inspect_cast,bits i hi]

end DCH.Unified.Merger.DisjointCoreFront
