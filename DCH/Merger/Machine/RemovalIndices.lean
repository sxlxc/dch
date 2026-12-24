module

public import DCH.Merger.Machine.RemovalOwnership
import Mathlib.Tactic

/-! Distinct locators, shell addresses and directory headers survive an
arbitrary packet replacement, including points shared by the two sources. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource.RemovalModel
open PointerMachine FingerTree.Code SourceSplice SharedHandle Alignment Creation Register
open scoped Classical

variable {d : Bool} {s m n : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item}
    {pre : List Cell} {old : Cell} {post xs : List Cell} {ids : Cell→ℕ} {pkt : List (Point×ℕ)}
local notation "Ctx" => Context d s m n I dir l r A B es pre old post xs ids pkt

theorem Context.oldLive (c : Ctx) {p : Point} (old_ : p∈(A++B).map Cell.point) : c.loc p∈s.heap.keys :=
  c.loc_old old_ ▸ Retained.read_live (c.input.ready.indexed.refs _ old_).2.2.1

theorem Context.newHandle (c : Ctx) {p : Point} (hp : p∈(c.A'++c.B').map Cell.point) (fresh : p∉(A++B).map Cell.point) :
    c.loc p∉m.heap.keys := by
  obtain ⟨v,hv,rfl⟩ := c.insert_origin hp fresh
  exact c.loc_new hv ▸ c.run.fresh _ hv (c.fresh_source fresh)

theorem Context.uniqueHandle (c : Ctx) {p q : Point} (hp : p∈(c.A'++c.B').map Cell.point) (hq : q∈(c.A'++c.B').map Cell.point)
    (eq : c.loc p=c.loc q) : p=q := by
  by_cases oldp : p∈(A++B).map Cell.point <;> by_cases oldq : q∈(A++B).map Cell.point
  · exact c.input.ready.indexed.uniqueHandle p oldp q oldq ((c.loc_old oldp).symm.trans (eq.trans (c.loc_old oldq)))
  · exact False.elim (c.newHandle hq oldq (eq ▸ c.input.ext.keys (c.oldLive oldp)))
  · exact False.elim (c.newHandle hp oldp (eq ▸ c.input.ext.keys (c.oldLive oldq)))
  · obtain ⟨x,hx,rfl⟩ := c.insert_origin hp oldp
    obtain ⟨y,hy,rfl⟩ := c.insert_origin hq oldq
    exact congrArg Cell.point (List.inj_on_of_nodup_map c.run.unique hx hy ((c.loc_new hx).symm.trans (eq.trans (c.loc_new hy))))

theorem Context.shellsIn (c : Ctx) {v : Cell} (mem : v∈c.A'++c.B') : v.addr∈m.heap.keys := by
  rcases c.new_or_old mem with a|b
  · exact c.input.chain.live _ (List.mem_map_of_mem a)
  · exact c.input.ext.keys (Retained.read_live (Retained.payload_old c.input.ready b).1)

theorem Context.separate (c : Ctx) {p : Point} (hp : p∈(c.A'++c.B').map Cell.point) : c.loc p∉addresses c.A' c.B' := by
  intro yes;obtain ⟨v,hv,eq⟩ := List.mem_map.mp yes
  by_cases same : p∈(A++B).map Cell.point
  · rcases c.new_or_old hv with fresh|old_
    · exact c.input.fresh _ (List.mem_map_of_mem (f:=Cell.addr) fresh) (eq ▸ c.oldLive same)
    · exact c.input.ready.indexed.separate _ same (eq.trans (c.loc_old same) ▸ List.mem_map_of_mem (f:=Cell.addr) old_)
  · exact c.newHandle hp same (eq ▸ c.shellsIn hv)

theorem Context.privateHeaders (c : Ctx) {p : Point} (hp : p∈(c.A'++c.B').map Cell.point) : c.loc p≠l ∧ c.loc p≠r ∧ c.loc p≠dir := by
  by_cases old_ : p∈(A++B).map Cell.point
  · rw [c.loc_old old_];exact c.input.ready.indexed.privateHeaders _ old_
  · have away {i : ℕ} (k : i∈[dir,l,r]) : c.loc p≠i := fun eq => c.newHandle hp old_ (eq ▸ c.input.ext.keys (Retained.root_live c.input.ready k))
    exact ⟨away (by simp),away (by simp),away (by simp)⟩

theorem Context.reserved (c : Ctx) (privacy : ∀ v∈xs, v.base∉[dir,l,r]) : Reserved dir l r c.A' c.B' := by
  intro i hdr k
  rcases List.mem_append.mp k with shell|base
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp shell
    rcases c.new_or_old hv with fresh|old_
    · exact c.input.fresh _ (List.mem_map_of_mem (f:=Cell.addr) fresh) (Retained.root_live c.input.ready hdr)
    · exact c.input.ready.reserved hdr (List.mem_append_left _ (List.mem_map_of_mem (f:=Cell.addr) old_))
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp base
    rcases c.new_or_old hv with fresh|old_
    · exact privacy v fresh hdr
    · exact c.input.ready.reserved hdr (List.mem_append_right _ (List.mem_map_of_mem (f:=Cell.base) old_))

private theorem edited_count (d : Bool) (A B pre : List Cell) (old : Cell) (post xs : List Cell) (e : cells d A B=pre++old::post) (i : ℕ) :
    (addresses (chain d A B pre xs post false) (chain d A B pre xs post true)).count i≤(addresses A B++xs.map Cell.addr).count i := by
  cases d <;> simp only [cells,Bool.false_eq_true,ite_false,ite_true] at e <;> subst_vars <;>
    simp [addresses,chain,cells,List.map_append,List.count_append,List.count_cons] <;> omega

theorem Context.shells (c : Ctx) : (addresses c.A' c.B').Nodup := by
  have all_ : (addresses A B++xs.map Cell.addr).Nodup := List.nodup_append.mpr ⟨c.input.ready.shells,c.input.chain.nodup,by
    intro a ha b hb eq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact c.input.fresh b hb (eq ▸ Retained.read_live (Retained.payload_old c.input.ready hv).1)⟩
  exact List.nodup_iff_count.mpr (fun i => (edited_count d A B pre old post xs c.split i).trans (List.nodup_iff_count.mp all_ i))

/-- Assemble the point-indexed representation from physical roots and the
post-publication fields. All address and source invariants follow from the edit. -/
theorem Context.model (c : Ctx) {after : Memory} (privacy : ∀ v∈xs, v.base∉[dir,l,r])
    (roots : HullRefresh.Roots after dir l r c.A' c.B') (directory : Directory after.heap dir (headers l r))
    (rows : ∀ p∈(c.A'++c.B').map Cell.point,
      (∃ b,Valid after.heap (c.loc p) p b (occurrences c.A' c.B' p)) ∧
      Backlinks after.heap (c.loc p) (occurrences c.A' c.B' p) ∧
      FingerTree.Code.read after.heap (c.loc p) 8=some (.ptr dir) ∧
      FingerTree.Code.read after.heap (c.loc p) 2=some (if p∈c.next.visible then Word.ptr (c.loc p) else .nil)) :
    Indexed after c.next dir l r c.A' c.B' c.loc :=
  ⟨c.legal.result,roots,directory,c.nextSide false,c.nextSide true,c.shells,c.reserved privacy,
    fun _ hp _ hq => c.uniqueHandle hp hq,fun _ => c.separate,fun _ => c.privateHeaders,rows⟩

end DCH.Merger.Physical.TwoSource.RemovalModel
