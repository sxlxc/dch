module

public import DCH.Merger.Machine.ReplacementPacket
public import DCH.Merger.Machine.DiscoveryRun
import Mathlib.Tactic

/-! Source and caller-base transport for a non-retaining, two-sided
replacement. The ghost locator of a new occurrence is exactly the
handle installed by the real registration pass. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource.RemovalModel
open PointerMachine FingerTree.Code SourceSplice SharedHandle Alignment Creation Register
open scoped Classical

structure Context (d : Bool) (s m n : Memory) (I : Inputs) (dir l r : ℕ) (A B : List Cell) (es : List Item)
    (pre : List Cell) (old : Cell) (post xs : List Cell) (ids : Cell→ℕ) (pkt : List (Point×ℕ)) : Prop where
  input : Native.OpenInput s m xs pkt I dir l r A B es d old.point (xs.map Cell.point)
  split : cells d A B=pre++old::post
  legal : LegalReplace I d old.point (xs.map Cell.point)
  gone : old.point∉xs.map Cell.point
  run : Discovery.Registered m n d dir (locate es old.point) xs (oldAt I es (cells (!d) A B)) ids

variable {d : Bool} {s m n : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item}
    {pre : List Cell} {old : Cell} {post xs : List Cell} {ids : Cell→ℕ} {pkt : List (Point×ℕ)}
local notation "Ctx" => Context d s m n I dir l r A B es pre old post xs ids pkt

def chain (d : Bool) (A B pre xs post : List Cell) (at_ : Bool) :=
  if at_=d then pre++xs++post else cells at_ A B

def loc (es : List Item) (xs : List Cell) (ids : Cell→ℕ) (p : Point) :=
  ((Partners.partner p xs).map ids).getD (locate es p)

abbrev Context.chain (_ : Ctx) := RemovalModel.chain d A B pre xs post
abbrev Context.A' (c : Ctx) := c.chain false
abbrev Context.B' (c : Ctx) := c.chain true
abbrev Context.loc (_ : Ctx) := RemovalModel.loc es xs ids
abbrev Context.next (_ : Ctx) := I.replace d old.point (xs.map Cell.point)
abbrev Context.src (_ : Ctx) := oldAt I es (cells (!d) A B)

theorem Context.cellSide (c : Ctx) (b : Bool) : cells b c.A' c.B'=c.chain b := by cases b <;> rfl

theorem Context.nextSide (c : Ctx) (b : Bool) : (c.chain b).map Cell.point=c.next.side b := by
  have oldSide := c.input.ready.side_points d
  rw [c.split,List.map_append,List.map_cons] at oldSide
  have inc := (BaseChain.of_canonical (c.input.ready.legal.side_canonical d)).increasing
  rw [←oldSide] at inc
  have miss : old.point∉pre.map Cell.point := fun h => ((List.pairwise_append.mp inc).2.2 _ h _ List.mem_cons_self).false
  have changed : Merger.splice old.point (xs.map Cell.point) (I.side d)=
    (pre++xs++post).map Cell.point := by rw [←oldSide,Merger.splice_at _ _ _ _ miss];simp
  by_cases same : b=d
  · subst b;cases d <;> simpa only [Context.chain,RemovalModel.chain,ite_true,Inputs.replace,Inputs.write,Inputs.side,Bool.false_eq_true,ite_false] using changed.symm
  · have h := c.input.ready.side_points b
    cases d <;> cases b <;> first | exact (same rfl).elim | exact h

theorem Context.ordered (c : Ctx) (b : Bool) : Increasing (c.chain b) := by
  apply (List.pairwise_map (f:=Cell.point) (R:=fun a b : Point => a.1<b.1)).mp
  rw [c.nextSide];exact (BaseChain.of_canonical (c.legal.result.side_canonical b)).increasing

theorem Context.inserted (c : Ctx) {v : Cell} (h : v∈xs) : v∈c.chain d := by
  simp only [Context.chain,RemovalModel.chain,ite_true];exact List.mem_append_left _ (List.mem_append_right _ h)

theorem Context.kept (c : Ctx) {b : Bool} {v : Cell} (was : v∈cells b A B) (stay : b≠d ∨ v.point≠old.point) : v∈c.chain b := by
  by_cases side : b=d
  · subst b
    have ne := stay.resolve_left (not_not_intro rfl)
    rw [c.split] at was
    rcases List.mem_append.mp was with u|u
    · simpa only [Context.chain,RemovalModel.chain,ite_true] using List.mem_append_left post (List.mem_append_left xs u)
    · have t := (List.mem_cons.mp u).resolve_left (fun eq => ne (eq ▸ rfl))
      simpa only [Context.chain,RemovalModel.chain,ite_true] using List.mem_append_right (pre++xs) t
  · simpa only [Context.chain,RemovalModel.chain,ite_false,side] using was

theorem Context.sides (c : Ctx) {b : Bool} {v : Cell} (h : v∈c.chain b) : v∈xs ∨ v∈cells b A B := by
  by_cases same : b=d
  · subst b;simp only [Context.chain,RemovalModel.chain,ite_true,List.mem_append] at h
    rw [c.split]
    rcases h with (h|h)|h
    · exact .inr (List.mem_append_left _ h)
    · exact .inl h
    · exact .inr (List.mem_append_right _ (List.mem_cons_of_mem _ h))
  · exact .inr (by simpa only [Context.chain,RemovalModel.chain,ite_false,same] using h)

theorem Context.new_or_old (c : Ctx) {v : Cell} (m : v∈c.A'++c.B') : v∈xs ∨ v∈A++B := by
  rcases List.mem_append.mp m with a|b
  · exact (c.sides a).imp_right (fun h => Retained.side_in (d:=false) h)
  · exact (c.sides b).imp_right (fun h => Retained.side_in (d:=true) h)

theorem Context.base_id (c : Ctx) {b : Bool} {v : Cell} (m : v∈c.chain b) :
    basesOf c.A' c.B' b v.point=v.base := by
  change SoloMachine.searchBase (cells b c.A' c.B') v.point=_
  rw [c.cellSide];apply SoloMachine.searchBase_mem _ m
  rw [c.nextSide]
  exact (BaseChain.of_canonical (c.legal.result.side_canonical b)).increasing.imp (fun h e => h.ne (congrArg Prod.fst e))

theorem Context.bases (c : Ctx) : (basesOf A B).update (basesOf c.A' c.B') I d old.point pkt := by
  constructor
  · intro b q h ne
    obtain ⟨v,hv,rfl⟩ := c.input.ready.find h
    exact (c.base_id (c.kept hv ne)).trans (c.input.ready.base_id hv).symm
  · intro p a m
    rw [←c.input.bases] at m;obtain ⟨v,hv,eq⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact c.base_id (c.inserted hv)

theorem Context.xOrder (c : Ctx) : Increasing xs := Discovery.increasing c.input.ready.legal c.legal c.gone

theorem Context.loc_new (c : Ctx) {v : Cell} (m : v∈xs) : c.loc v.point=ids v := by
  simp only [Context.loc,RemovalModel.loc,partner_eq c.xOrder m,Option.map_some,Option.getD_some]

theorem partner_absent {p : Point} {ys : List Cell} : Partners.partner p ys=none ↔ p∉ys.map Cell.point := by
  simp [Partners.partner,List.find?_eq_none,List.mem_map]

theorem Context.old_position (c : Ctx) {p : Point} (m : p∈(A++B).map Cell.point) (inNew : p∈xs.map Cell.point) :
    ∃ v∈cells (!d) A B,v.point=p := by
  have no := Creation.LegalReplace.absent_old c.input.ready.legal c.legal c.gone inNew
  have oldmem : p∈(cells d A B).map Cell.point++(cells (!d) A B).map Cell.point := by
    cases d <;> simpa [cells,List.map_append,or_comm] using m
  exact List.mem_map.mp ((List.mem_append.mp oldmem).resolve_left (c.input.ready.side_points d ▸ no))

theorem Context.loc_old (c : Ctx) {p : Point} (mem : p∈(A++B).map Cell.point) : c.loc p=locate es p := by
  by_cases present : p∈xs.map Cell.point
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp present
    obtain ⟨other,ho,same⟩ := c.old_position mem (List.mem_map_of_mem hv)
    have partner : Partners.partner v.point (cells (!d) A B)=some other := same ▸ partner_eq (c.input.ready.order _) ho
    have found : c.src v=some ⟨other,locate es v.point,markWord I.visible es v.point⟩ := by simp [Context.src,oldAt,partner]
    exact (c.loc_new hv).trans (c.run.shared v hv _ found)
  · simp only [Context.loc,RemovalModel.loc,partner_absent.mpr present,Option.map_none,Option.getD_none]

theorem Context.oldVisible (c : Ctx) {p : Point} (vis : p∈I.visible) : p∈(A++B).map Cell.point := by
  have src : p∈I.left.toFinset∪I.right.toFinset := upperVertices_subset _ (mem_upperChain.mp vis)
  simpa only [List.map_append,c.input.ready.left,c.input.ready.right,List.mem_append,List.mem_toFinset,Finset.mem_union] using src

theorem Context.stable (c : Ctx) {p : Point} (vis : p∈I.visible) : c.loc p=locate es p := c.loc_old (c.oldVisible vis)

end DCH.Merger.Physical.TwoSource.RemovalModel
