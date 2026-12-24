module

public import DCH.Merger.Machine.TwoSourceCode
import Mathlib.Tactic

/-! Recover source threads and the designated old record after all new
occurrences have been registered. Registration may update a coincident
opposite handle, including formerly hidden vertices. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.TwoSource
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation SharedHandle.Register
open scoped Classical

theorem thread_patch {h k : Storage} {touched_ : List ℕ} (patch : Patch h k touched_) {z ys} (s : Thread h z ys) : Thread k z ys :=
  ⟨Retained.links_transfer s.forward (fun i _ w => patch.payload i 1 w (.inr rfl)),
    Retained.links_transfer s.backward (fun i _ w => patch.previous i w),s.unique,patch.chain s.cells⟩

structure Registered {s m n : Memory} {I dir l r A B es d p L xs pkt}
    (data : Native.OpenInput s m xs pkt I dir l r A B es d p L) (ids : Cell → ℕ) : Prop where
  output : Discovery.Registered m n d dir (locate es p) xs (oldAt I es (cells (!d) A B)) ids
  gone : p∉xs.map Cell.point

variable {s m n : Memory} {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {d : Bool} {p : Point} {L : List Point} {xs : List Cell} {pkt : List (Point × ℕ)} {ids : Cell → ℕ}
variable {data : Native.OpenInput s m xs pkt I dir l r A B es d p L} (ready : @Registered s m n I dir l r A B es d p L xs pkt data ids)
include ready

omit ready in
include data in
theorem outside_packet {i : ℕ} (live : i∈s.heap.keys) : i∉xs.map Cell.addr := fun mem => data.fresh i mem live

omit ready in
include data in
theorem untouched_handle {i : ℕ} (live : i∈s.heap.keys)
    (dis : ∀ q∈xs,∀ z,oldAt I es (cells (!d) A B) q=some z → i≠z.handle) :
    i∉touched (oldAt I es (cells (!d) A B)) xs := by
  intro hit
  obtain ⟨q,hq,inc⟩ := List.mem_flatMap.mp hit
  have ne : i≠q.addr := fun eq => outside_packet (data:=data) live (eq ▸ List.mem_map_of_mem (f:=Cell.addr) hq)
  cases h : oldAt I es (cells (!d) A B) q with
  | none => simp [writes,h,ne] at inc
  | some z => simp [writes,h,ne,dis q hq z h] at inc

theorem Registered.header {i : ℕ} (hi : i∈[dir,l,r]) {f : Fin 9} {w : Word} (scratch : f≠5 ∧ f≠6)
    (prior : FingerTree.Code.read s.heap i f=some w) : FingerTree.Code.read n.heap i f=some w := by
  have live := Retained.read_live prior
  apply ready.output.fields _ _ _ (outside_packet (data:=data) live) (untouched_handle (data:=data) live ?_) (.inr scratch) (Extends.read data.ext prior)
  intro q _ z eq same
  obtain ⟨_,j,hj,id,_⟩ := data.ready.opposite_location eq
  have other := data.ready.privateHeaders j hj
  have x : j.addr=i := id.trans same.symm
  rcases (show i=dir ∨ i=l ∨ i=r by simpa using hi) with rfl|rfl|rfl <;> tauto

theorem Registered.directory : Directory n.heap dir (headers l r) :=
  ⟨fun t => ready.header (by simp) (by cases t <;> decide) (data.ready.directory.header t),
    fun t => ready.header (by cases t <;> simp [headers]) (by decide) (data.ready.directory.parent t)⟩

theorem Registered.thread (t : Bool) : Thread n.heap (headers l r t) (cells t A B) := by
  apply thread_patch ready.output.patch
  apply Thread.extend _ data.ext
  cases t <;> first | exact data.ready.roots.leftSource | exact data.ready.roots.rightSource

theorem Registered.previous {q : Point} (hp : q∈(A++B).map Cell.point) (skip : q∉xs.map Cell.point) :
    ∃ b, Valid n.heap (locate es q) q b (occurrences A B q) := by
  obtain ⟨⟨b,va⟩,_⟩ := data.ready.indexed.refs q hp
  have live := Retained.read_live va.primary
  have untouched := untouched_handle (data:=data) live (fun v hv z hit same => by
    obtain ⟨_,_,hid,_⟩ := oldAt_some hit
    have op := oldAt_some hit
    have pt := List.mem_map_of_mem (f:=Cell.point) (Retained.side_in op.1)
    rw [op.2.1] at pt
    exact skip ((data.ready.indexed.uniqueHandle _ hp _ pt (same.trans hid)) ▸ List.mem_map_of_mem (f:=Cell.point) hv))
  have nd := data.ready.indexed.privateHeaders q hp
  have untouched' : locate es q∉[dir]++xs.map Cell.addr++touched (oldAt I es (cells (!d) A B)) xs :=
    by simp [nd.2.2,outside_packet (data:=data) live,untouched]
  exact ⟨b,ready.output.patch.valid ((Retained.extend_patch data.ext).valid va (by simp)) untouched'⟩

theorem Registered.source {old : Cell} (hm : old∈cells d A B) (pt : old.point=p) :
    ∃ b,Valid n.heap (locate es p) p b (owners d old (Retained.opposite d A B old)) := by
  have h := ready.previous (pt ▸ List.mem_map_of_mem (f:=Cell.point) (Retained.side_in hm)) ready.gone
  simpa only [←pt,Retained.occurrence_old data.ready hm] using h

end DCH.Merger.Physical.TwoSource
