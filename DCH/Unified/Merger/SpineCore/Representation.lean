module
public import DCH.Unified.Merger.SpineCore.Order
public import DCH.Unified.Merger.DisjointCoreCreate
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open DisjointCoreWindow
open DCH.JoinDelete.Physical (Directory)

structure SpineOverlay (x : Data) (g h : Heap) : Prop extends Mask g h (schedule x) where
  nonempty : spine x ≠ []
  streams : ∀ d, (spine x).filter (fun z => z.polarity == d) = History.plain x d
  links : SitesLinked x h
  endpoints : CutEndpoints x h
  caches : ∀ v ∈ x.all, ∃ row, h.lookup v.cache = some row ∧
    (row 8 = .nil ∨ ∃ z ∈ spine x, row 8 = .ptr z.addr)
  geometry : ∀ᶠ τ in levels, ∀ A, Certificate τ A x → ∃ c, Geometry τ A x h c

/-- All witnesses refer to the same live graph, including the placement
table and the input names. The underlying core owns exactly the same keys. -/
structure SpineCoreRep (d : Directory) (r : ℕ) (I : Inputs) (H : Finset Point)
    (u : Name) (k : ℕ) (h : Heap) : Prop where
  layout : ∃ x base tab g, LiveGraph x r base g tab ∧ Logical x I H u ∧ Bases d I x g ∧
    k = charge I x ∧ SpineOverlay x g h ∧ h.lookup r = some (headerRow x)

opaque allowance : {n : ℕ // 64 + C_core ≤ n ∧ DisjointCoreCreate.C_create ≤ n} :=
  ⟨max (64 + C_core) DisjointCoreCreate.C_create,le_max_left ..,le_max_right ..⟩

def C_spine := allowance.val

theorem core_le : 64 + C_core ≤ C_spine := allowance.property.1

theorem hC_spine : 0 < C_spine := hC.trans_le ((Nat.le_add_left ..).trans core_le)

theorem SpineOverlay.owner_closed {x : Data} {g h : Heap} {t : Params} {A : Inputs}
    {c : Columns} {i a : ℕ} {row : Row} {j : Fin 10}
    (ov : SpineOverlay x g h) (geo : Geometry t A x h c)
    (pending : OwnerPort (schedule x) i j)
    (lk : h.lookup i = some row) (ptr : row j = .ptr a) : a ∈ h.keys := by
  have live : ∀ z ∈ spine x, z.addr ∈ h.keys := by
    intro z m
    obtain ⟨pre,post,path⟩ := List.append_of_mem m
    obtain ⟨_,rd,_⟩ := ov.links _ _ _ path
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  obtain ⟨p,n,six,seven,rfl,hit⟩ := pending
  suffices ∀ d phase, p ∈ (jobs x d phase).map phase.patch → a ∈ h.keys by
    simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at n
    rcases n with n|n|n|n|n|n <;> exact this _ _ n
  intro d phase m
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
  cases phase with
  | lane | cut =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp me
    exact absurd six (show (8 : Fin 10) ≠ 6 by decide)
  | site =>
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp me
    have own : z ∈ x.both := by cases d <;> simp [Data.both,mz]
    cases e : z.owner with
    | none =>
      rw [siteEntry,e] at six
      exact absurd six (show (7 : Fin 10) ≠ 6 by decide)
    | some o =>
      rw [siteEntry,e] at lk hit
      obtain ⟨_,_,_,_,pre,post,path,_,_,_,read,left,right⟩ := geo.owners z own o e
      obtain rfl := Option.some.inj (read.symm.trans lk)
      rcases hit with rfl | rfl
      · have eq := left.symm.trans ptr
        cases m : pre.getLast? with
        | none => rw [m] at eq; contradiction
        | some w =>
          rw [m] at eq
          exact Word.ptr.inj eq ▸ live w (by rw [path]; exact List.mem_append_left _ (List.mem_of_getLast? m))
      · have eq := right.symm.trans ptr
        cases m : post.head? with
        | none => rw [m] at eq; contradiction
        | some w =>
          rw [m] at eq
          exact Word.ptr.inj eq ▸ live w (by rw [path]; exact List.mem_append_right _ (List.mem_of_head? m))

namespace SpineCoreRep
variable {d e : Directory} {r k : ℕ} {I : Inputs} {H : Finset Point} {u : Name} {h : Heap}
  (rep : SpineCoreRep d r I H u k h)
include rep

theorem underlying : ∃ x g, CoreRep d r I H u k g ∧ SpineOverlay x g h := by
  obtain ⟨x,base,tab,g,live,lo,dir,cost,overlay,_⟩ := rep.layout
  exact ⟨x,g,⟨x,base,tab,live,lo,dir,cost⟩,overlay⟩

theorem root_mem : r ∈ h.keys := by
  obtain ⟨_,_,a,b⟩ := rep.underlying
  rw [b.keys];exact a.root_mem

theorem live_space : h.keys.card ≤ C_spine * volume I := by
  obtain ⟨_,_,a,b⟩ := rep.underlying
  rw [b.keys]
  exact a.live_space.trans (Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans core_le))

theorem base_disjoint :
    (∀ p ∈ I.points, d.base p ∉ h.keys) ∧ Set.InjOn d.base (↑I.points : Set Point) := by
  obtain ⟨_,_,a,b⟩ := rep.underlying
  rw [b.keys];exact a.base_disjoint

theorem locator_base : ∀ p ∈ I.visible, ∃ row, h.lookup (u p) = some row ∧
    row 0 = .ptr (d.base p) ∧ row 4 = TieBookWrapper.bit (Tie.leader I H p) := by
  obtain ⟨_,_,a,b⟩ := rep.underlying
  intro p m
  obtain ⟨_,lk,ptr,side⟩ := a.locator_base p m
  obtain ⟨_,rd,eq⟩ := b.read lk
  exact ⟨_,rd,(eq 0 (by decide)).trans ptr,(eq 4 (by decide)).trans side⟩

theorem inj_loc : Set.InjOn u (Tie.Book.scope I) := by
  obtain ⟨_,_,a,_⟩ := rep.underlying
  exact a.inj_loc

theorem closed_ptrs : ∀ i row, h.lookup i = some row → ∀ j : Fin 10, ∀ a, row j = .ptr a →
    a ∈ h.keys ∨ ∃ p ∈ I.points, a = d.base p := by
  obtain ⟨x,base,tab,g,live,logic,dir,cost,overlay,_⟩ := rep.layout
  have core : CoreRep d r I H u k g := ⟨x,base,tab,live,logic,dir,cost⟩
  obtain ⟨_,cert,geo⟩ := (logic.cert.and overlay.geometry).exists
  obtain ⟨_,geom⟩ := geo _ cert
  intro i row rd j a ptr
  have mem := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  rw [overlay.keys] at mem ⊢
  obtain ⟨old,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
  obtain ⟨_,hit,ok⟩ := overlay.rows _ _ lk
  obtain rfl := Option.some.inj (hit.symm.trans rd)
  rcases ok j with e|⟨_,_,⟨_,n,q⟩,_⟩
  · exact core.closed_ptrs i old lk j a (e.symm.trans ptr)
  rcases n with n|pending
  · exact .inl (Word.ptr.inj (q.symm.trans ptr) ▸ n)
  rw [← overlay.keys]
  exact .inl (overlay.owner_closed geom pending hit ptr)

theorem rep_congr_dir (same : ∀ p ∈ I.points, e.base p = d.base p) :
    SpineCoreRep e r I H u k h := by
  obtain ⟨x,base,tab,g,a,l,dir,cost,overlay,lk⟩ := rep.layout
  refine ⟨x,base,tab,g,a,l,⟨?_,?_,?_⟩,cost,overlay,lk⟩
  · intro p m
    rw [same p m];exact dir.outside p m
  · intro p mp q mq eq
    exact dir.inj mp mq ((same p mp).symm.trans (eq.trans (same q mq)))
  intro v m j n
  obtain ⟨p,eq⟩ := dir.realBase v m j n
  exact ⟨p,eq.trans (same _ p).symm⟩

end SpineCoreRep

end DCH.Unified.Merger.SpineCore
