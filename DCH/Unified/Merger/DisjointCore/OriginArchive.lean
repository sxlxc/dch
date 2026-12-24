module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.DisjointCore.OriginUnique
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Origins
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical


open Overlay PerturbCmp
variable {S T : Finset Point} {G : Finset Shortcut} {tab : CandidateTable S}
  {t : Params} {ss : List SiteData} {v : Loc} {high : Bool} {I J : Inputs} {x : Data}

theorem groups {ps : List (HeldSegment T G tab)} {gs : List (List SiteData)}
    (order : (ps.map Seeding.columns).Pairwise (fun a b => a.2 ≤ b.1))
    (rows : ps.Forall₂ (fun z rows => aligned t z.cells rows ∧
      SiteBand.Tiling (discretize T G) z.a.point.1 z.b.point.1 (cellBands z.cells)) gs)
    (high : Bool) (v : Loc) :
    Unique high v gs.flatten ∧ ∀ s ∈ gs.flatten, OriginAt s high v →
      ∃ p ∈ ps, Inside high p.a.point.1 (v.eval t).1 p.b.point.1 := by
  induction rows with
  | nil => simp [Unique]
  | @cons p ss ps gs head _ ih =>
    obtain ⟨l,r⟩ := List.pairwise_cons.mp order
    obtain ⟨u,b⟩ := block p.cells head.1 head.2 high v
    obtain ⟨k,rest⟩ := ih r
    rw [List.flatten_cons]
    constructor
    · apply join u k
      intro s m a z n c
      obtain ⟨w,q,inside⟩ := rest _ n c
      have border : p.b.point.1 ≤ w.a.point.1 := l (Seeding.columns w) (List.mem_map_of_mem q)
      have d : Inside high p.a.point.1 (v.eval t).1 p.b.point.1 := b s m a
      cases high <;> simp [Inside] at d inside <;> linarith
    intro s m a
    rcases List.mem_append.mp m with n|n
    · exact ⟨p,List.mem_cons_self,b _ n a⟩
    obtain ⟨w,q,inside⟩ := rest _ n a
    exact ⟨w,.tail _ q,inside⟩

theorem ordinary {b : Bool} {s : SiteData} (c : BareCertificate t J x) (m : s ∈ x.archive b)
    (n : OriginAt s high v) : s.owner = none := by
  cases eq : s.owner with
  | none => rfl
  | some o =>
    obtain ⟨_,_,_,_,_,_,_,lo,hi,_⟩ := (c.directions b).crossings _ m o eq
    have bad := n.1
    cases high
    · have e : s.lo.kind = .equality := lo.1
      change s.lo.kind = .established at bad
      rw [e] at bad;contradiction
    have e : s.hi.kind = .equality := hi.1
    change s.hi.kind = .established at bad
    rw [e] at bad;contradiction

theorem lane (b : Bool) (pad : TieBookWrapper.Padded I J) (c : BareCertificate t J x)
    (high : Bool) (v : Loc) : Unique high v (x.archive b) := by
  have gp : GeneralPosition ((J.side b).toFinset ∪ (J.side (!b)).toFinset : Finset Point) := by
    cases b
    · exact pad.general
    rw [Finset.union_comm];exact pad.general
  have sep : Disjoint (J.side b).toFinset (J.side (!b)).toFinset := by
    cases b
    · exact pad.apart
    exact pad.apart.symm
  have order : (realBands (J.side b) (J.side (!b))).Pairwise (fun a c => a.2 ≤ c.1) := by
    rw [pad.legal.side_canonical b,pad.legal.side_canonical (!b)]
    exact realBands_order gp sep
  obtain ⟨_,_,_,eq,rows,good⟩ := (c.directions b).archive
  rw [← eq] at order
  have uniq := (groups order good high v).1
  rw [rows] at uniq
  intro s m n z q k
  exact uniq s (List.mem_filter.mpr ⟨Data.mem_serial.mpr m,by simp [ordinary c m n]⟩) n
    z (List.mem_filter.mpr ⟨Data.mem_serial.mpr q,by simp [ordinary c q k]⟩) k

theorem unique_before {r h H u} (g : Graph x r h) (logic : BareLogical x I H u) (high : Bool) (v : Loc) :
    Unique high v x.both := by
  obtain ⟨t,pad,c,_⟩ := logic.geometry.exists
  have mem {s : SiteData} {b : Bool} (m : s ∈ x.archive b) (n : OriginAt s high v) : v ∈ x.lane b := by
    obtain ⟨xs,ys,e,lo,hi⟩ := logic.index.span b s m (ordinary c m n)
    rw [← n.2,e]
    cases high
    · rw [List.append_assoc]
      exact List.mem_append_right _ (List.mem_of_head? lo)
    exact List.mem_append_left _ (List.mem_of_getLast? hi)
  apply join (lane false pad c high v) (lane true pad c high v)
  intro s m n z q k
  exact (Placement.distinct g).2.2 (mem m n) (mem q k)

theorem unique {r h H u} (g : Graph x r h) (logic : Logical x I H u) (high : Bool) (v : Loc) :
    Unique high v x.both := unique_before g logic.bare high v

end DCH.Unified.Merger.DisjointCore.Origins
