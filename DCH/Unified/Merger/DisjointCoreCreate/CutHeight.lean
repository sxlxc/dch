module
public import DCH.Unified.Merger.DisjointCoreCreate.SpanPlan
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open Overlay Set SymbolicCreate

namespace Cuts

def Between (v : Loc) (c : Cut) :=
  before v.point c.left.point = false ∧ before c.right.point v.point = false

def Marked (x : Data) (b : Bool) :=
  ∀ v ∈ x.lane b, ∀ c ∈ x.cuts b, (v.shortcut = some c.addr ↔ Between v c) ∧
    c.left.point ∈ (x.lane b).map Loc.point ∧ c.right.point ∈ (x.lane b).map Loc.point

theorem height {S : Finset Point} {k : Shortcut} {p : Point}
    (l : k.left ∈ upperVertices S) (r : k.right ∈ upperVertices S)
    (q : p ∈ upperVertices S) :
    k.height p.1 < p.2 ↔ p.1 ∈ Ioo k.left.1 k.right.1 := by
  rw [← k.cut_vertices l r q]
  constructor
  · intro lt m;exact lt.not_ge ((mem_clippedRegion.mp m).2 k (by simp))
  intro outside
  by_contra! le
  exact outside (mem_clippedRegion.mpr ⟨q.1,by simpa using le⟩)

theorem strictLocal_of_vertices {S T : Finset Point} {k : Shortcut}
    (left : k.left ∈ upperVertices T) (right : k.right ∈ upperVertices T)
    (effective : k.effective T) (local_ : k.Local (upperClosure S) (upperClosure T)) :
    StrictLocal k S T := by
  intro p hp hx
  rw [k.extent_of_vertices left right] at hx
  have ends : k.height k.left.1 = k.left.2 ∧ k.height k.right.1 = k.right.2 := by
    refine ⟨by simp [Shortcut.height], ?_⟩
    unfold Shortcut.height edgeSlope
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr k.ordered.ne')]
    ring
  rcases eq_or_lt_of_le hx.1 with eq | lo
  · have h := local_ p hp k.left left.1 eq.symm (by rw [← eq, ends.1])
    by_cases lt : p.2 < k.height p.1
    · exact .inl lt
    exact .inr (.inl ⟨Prod.ext eq.symm (by rw [← ends.1, eq]; exact (h.resolve_left lt).1.antisymm (le_of_not_gt lt)),
      upperVertices_subset _ left⟩)
  rcases eq_or_lt_of_le hx.2 with eq | hi
  · have h := local_ p hp k.right right.1 eq (by rw [eq, ends.2])
    by_cases lt : p.2 < k.height p.1
    · exact .inl lt
    exact .inr (.inr ⟨Prod.ext eq (by rw [← ends.2, ← eq]; exact (h.resolve_left lt).1.antisymm (le_of_not_gt lt)),
      upperVertices_subset _ right⟩)
  obtain ⟨v, mv, above⟩ := effective
  have mid := (height left right mv).mp above
  have higher {a b : Point} (ha : a ∈ upperClosure T) (hb : b ∈ upperClosure T)
      (ha' : k.height a.1 ≤ a.2) (hb' : k.height b.1 ≤ b.2)
      (ab : a.1 < b.1) (col : p.1 ∈ Set.Ioo a.1 b.1)
      (strict : k.height a.1 < a.2 ∨ k.height b.1 < b.2) : p.2 < k.height p.1 := by
    let u := (b.1-p.1)/(b.1-a.1)
    let v := (p.1-a.1)/(b.1-a.1)
    have hu : 0 < u := div_pos (sub_pos.mpr col.2) (sub_pos.mpr ab)
    have hv : 0 < v := div_pos (sub_pos.mpr col.1) (sub_pos.mpr ab)
    have sum : u+v=1 := by dsimp [u,v]; field_simp; ring
    have xeq : u*a.1+v*b.1=p.1 := by dsimp [u,v]; field_simp; ring
    have affine : u*k.height a.1 + v*k.height b.1 = k.height p.1 := by
      unfold Shortcut.height
      linear_combination (k.left.2 - edgeSlope k.left k.right * k.left.1) * sum +
        edgeSlope k.left k.right * xeq
    have bound : k.height p.1 < u*a.2+v*b.2 := by
      rw [← affine]
      rcases strict with h | h
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hu) (mul_le_mul_of_nonneg_left hb' hv.le)
      · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha' hu.le) (mul_lt_mul_of_pos_left h hv)
    have qmem : (p.1, u*a.2+v*b.2) ∈ upperClosure T :=
      (Prod.ext xeq rfl : u • a + v • b = (p.1, u*a.2+v*b.2)) ▸
        (convex_upperClosure T) ha hb hu.le hv.le sum
    exact (local_ p hp _ qmem rfl bound.le).resolve_right (fun e => bound.ne e.2.symm)
  apply Or.inl
  rcases lt_trichotomy p.1 v.1 with lt | eq | gt
  · exact higher left.1 mv.1 ends.1.le above.le mid.1 ⟨lo, lt⟩ (.inr above)
  · exact (local_ p hp v mv.1 eq (by rw [eq]; exact above.le)).resolve_right
      (fun e => above.ne (by rw [eq] at e; exact e.2.symm))
  exact higher mv.1 right.1 above.le ends.2.le mid.2 ⟨gt, hi⟩ (.inl above)

variable {x : Data} {I J : Inputs} {b : Bool} {t : Params} {h : Heap}

theorem below (p : Bridge.Projection x I J t) (marked : Marked x b)
    (facts : CutFacts x J t b) (v : Loc) (m : v ∈ x.lane b) (c : Cut) (n : c ∈ x.cuts b) :
    Between v c ↔ ∃ k, c.symbolic.evalOption t = some k ∧
      k.height (v.eval t).1 < (v.eval t).2 := by
  obtain ⟨_,l,r⟩ := marked v m c n
  obtain ⟨a,left,ea⟩ := List.mem_map.mp l
  obtain ⟨z,right,ez⟩ := List.mem_map.mp r
  let k : Shortcut := ⟨c.left.eval t,c.right.eval t,facts.valid _ n⟩
  have eq : c.symbolic.evalOption t = some k := SymShortcut.evalOption_eq_some rfl rfl
  have upper (u : Loc) (hu : u ∈ x.lane b) : u.eval t ∈ upperVertices (J.side b).toFinset := by
    rw [← mem_upperChain,← p.chain b]
    exact List.mem_map_of_mem hu
  have rel : Between v c ↔ k.height (v.eval t).1 < (v.eval t).2 := by
    have u : c.left.eval t = a.eval t := by rw [Loc.eval,Loc.eval,ea]
    have w : c.right.eval t = z.eval t := by rw [Loc.eval,Loc.eval,ez]
    rw [height (k:=k) (by rw [show k.left = a.eval t from u];exact upper _ left)
      (by rw [show k.right = z.eval t from w];exact upper _ right) (upper _ m)]
    change Between v c ↔ (v.eval t).1 ∈ Set.Ioo (c.left.eval t).1 (c.right.eval t).1
    rw [u,w,Between,← ea,← ez]
    simp only [← Bool.not_eq_true,p.le (inAll m) (inAll left),
      p.le (inAll right) (inAll m),not_le,Set.mem_Ioo]
  exact ⟨fun y => ⟨k,eq,rel.mp y⟩,fun ⟨_,e,lt⟩ => rel.mpr (Option.some.inj (e.symm.trans eq) ▸ lt)⟩


theorem initial_fields (pr : Bridge.Projection x I J t) (body : Assembled x h)
    (marked : Marked x b) (f : CutFacts x J t b) :
    ∃ _ : (∀ v ∈ x.lane b, ∀ c ∈ x.cuts b, v.shortcut = some c.addr ↔
        ∃ k, c.symbolic.evalOption t = some k ∧ k.height (v.eval t).1 < (v.eval t).2),
      (∀ c ∈ x.cuts b, wellFormedTag c.left.point ∧ wellFormedTag c.right.point) ∧
      (∀ k ∈ x.family t b, StrictLocal k (J.side (!b)).toFinset (J.side b).toFinset) ∧
      (∀ c ∈ x.cuts b, ∃ a z, a ∈ x.lane b ∧ z ∈ x.lane b ∧
        a.shortcut = none ∧ z.shortcut = none ∧
        a.point = c.left.point ∧ z.point = c.right.point ∧
        (∃ v ∈ x.lane b, v.shortcut = some c.addr) ∧
        (∀ v ∈ x.lane b, v.shortcut = some c.addr ↔
          (v.eval t).1 ∈ Ioo (a.eval t).1 (z.eval t).1)) := by
  have owners v mv c mc := (marked v mv c mc).1.trans (below pr marked f v mv c mc)
  have upper (v : Loc) (m : v ∈ x.lane b) : v.eval t ∈ upperVertices (J.side b).toFinset := by
    rw [← mem_upperChain, ← pr.chain]
    exact List.mem_map_of_mem m
  have loc (p : Point) (m : p ∈ upperVertices (J.side b).toFinset) : ∃ v ∈ x.lane b, v.eval t = p :=
    List.mem_map.mp (by rw [pr.chain]; exact mem_upperChain.mpr m)
  have ends (c : Cut) (mc : c ∈ x.cuts b) (p : Point) (mv : p ∈ upperVertices (J.side b).toFinset) :
      c.left.point ∈ (x.lane b).map Loc.point ∧ c.right.point ∈ (x.lane b).map Loc.point := by
    obtain ⟨v, m, _⟩ := loc p mv
    exact (marked v m c mc).2
  have tips {c : Cut} {k : Shortcut} (eq : c.symbolic.evalOption t = some k) :
      k.left = c.left.eval t ∧ k.right = c.right.eval t := by
    unfold SymShortcut.evalOption at eq
    split at eq
    · cases Option.some.inj eq
      exact ⟨rfl,rfl⟩
    contradiction
  have verts {c : Cut} {k : Shortcut} (mc : c ∈ x.cuts b) (eq : c.symbolic.evalOption t = some k)
      (mk : k ∈ x.family t b) : ∃ a z, a ∈ x.lane b ∧ z ∈ x.lane b ∧
      a.point = c.left.point ∧ z.point = c.right.point ∧ a.eval t = k.left ∧ z.eval t = k.right := by
    obtain ⟨p, mp, _⟩ := (f.active k mk).1
    obtain ⟨l,r⟩ := ends c mc p mp
    obtain ⟨a, ma, ea⟩ := List.mem_map.mp l
    obtain ⟨z, mz, ez⟩ := List.mem_map.mp r
    obtain ⟨hl,hr⟩ := tips eq
    exact ⟨a,z,ma,mz,ea,ez,by rw [hl, Loc.eval, Loc.eval, ea],by rw [hr, Loc.eval, Loc.eval, ez]⟩
  have eval (c : Cut) (mc : c ∈ x.cuts b) : ∃ k, c.symbolic.evalOption t = some k ∧ k ∈ x.family t b := by
    let k : Shortcut := ⟨c.left.eval t, c.right.eval t, f.valid c mc⟩
    have eq : c.symbolic.evalOption t = some k := SymShortcut.evalOption_eq_some rfl rfl
    exact ⟨k,eq,List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨c,mc,eq⟩)⟩
  refine ⟨owners, ?_, ?_, ?_⟩
  · intro c mc
    obtain ⟨k,eq,mk⟩ := eval c mc
    obtain ⟨a,z,ma,mz,ea,ez,_,_⟩ := verts mc eq mk
    exact ⟨ea ▸ wellFormedTag_of_mem_activePool (pr.pool a (inAll ma)),
      ez ▸ wellFormedTag_of_mem_activePool (pr.pool z (inAll mz))⟩
  · intro k mk
    obtain ⟨c,mc,eq⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp mk)
    obtain ⟨a,z,ma,mz,_,_,l,r⟩ := verts mc eq mk
    exact strictLocal_of_vertices (l ▸ upper a ma) (r ▸ upper z mz) (f.active k mk).1 (f.active k mk).2
  intro c mc
  obtain ⟨k,eq,mk⟩ := eval c mc
  obtain ⟨a,z,ma,mz,ea,ez,l,r⟩ := verts mc eq mk
  have left := l ▸ upper a ma
  have right := r ▸ upper z mz
  have clear (v : Loc) (mv : v ∈ x.lane b) (tip : v.eval t = k.left ∨ v.eval t = k.right) :
      v.shortcut = none := by
    by_contra ne
    obtain ⟨i,mi⟩ := Option.ne_none_iff_exists'.mp ne
    have side := (body.lanes b).cells
    obtain ⟨j,hj,at_⟩ := List.mem_iff_getElem.mp mv
    have vb : v.side = b := at_ ▸ (side j hj).1
    have mem := body.shortcut v (inAll mv) i mi
    rw [vb] at mem
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mem
    obtain ⟨g,eg,lt⟩ := (owners v mv q mq).mp mi
    have mg : g ∈ x.family t b := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨q,mq,eg⟩)
    have on : (v.eval t).1 ∈ k.extent (upperClosure (J.side b).toFinset) := by
      rw [k.extent_of_vertices left right]
      rcases tip with e | e
      · rw [e]; exact ⟨le_rfl,k.ordered.le⟩
      rw [e]; exact ⟨k.ordered.le,le_rfl⟩
    have hit : (v.eval t).1 ∈ g.extent (upperClosure (J.side b).toFinset) := by
      obtain ⟨y,hy,my⟩ := (upper v mv).1
      exact ⟨y,lt.le.trans hy,my⟩
    by_cases same : k = g
    · subst g
      have ⟨hl,hr⟩ := (height left right (upper v mv)).mp lt
      rcases tip with e | e
      · exact hl.ne (congrArg Prod.fst e).symm
      exact hr.ne (congrArg Prod.fst e)
    exact Set.disjoint_left.mp (f.apart mk mg same) on hit
  obtain ⟨p,mp,hit⟩ := (f.active k mk).1
  obtain ⟨v,mv,ep⟩ := loc p mp
  refine ⟨a,z,ma,mz,clear a ma (.inl l),clear z mz (.inr r),ea,ez,
    ⟨v,mv,(owners v mv c mc).mpr ⟨k,eq,ep.symm ▸ hit⟩⟩,?_⟩
  intro w mw
  rw [owners w mw c mc,l,r,← height left right (upper w mw)]
  exact ⟨fun ⟨g,eg,lt⟩ => Option.some.inj (eg.symm.trans eq) ▸ lt, fun lt => ⟨k,eq,lt⟩⟩

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
