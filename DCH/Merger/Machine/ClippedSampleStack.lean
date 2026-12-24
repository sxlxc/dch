module

public import DCH.Merger.Machine.ClippedEdgeSamples
import Mathlib.Tactic

/-! Materialize the local search samples in a temporary linked list. Each
successful emission allocates exactly one row, and writes only that row.
Field 7 is its previous sample and fields 3, 4 and 5 are its coordinates. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay SpliceView SharedHandle
open scoped Classical

def sampleHead (xs : List (ℕ × Point)) : Word := name (xs.head?.map Prod.fst)

def SampleRows (h : Storage) : List (ℕ × Point) → Prop
  | [] => True
  | (i,p)::xs => Sample h i p ∧ read h i 7=some (sampleHead xs) ∧ SampleRows h xs

structure SampleStack (s : Mem) (points : List Point) (base : Finset ℕ) where
  rows : List (ℕ × Point)
  values : rows.map Prod.snd=points
  top : s.reg 156=sampleHead rows
  stored : SampleRows s.heap rows
  distinct : (rows.map Prod.fst).Nodup
  baseLive : base⊆s.heap.keys
  private_ : ∀i∈rows.map Prod.fst,i∉base

def Grows (h k : Storage) : Prop := h.keys⊆k.keys ∧ ∀i∈h.keys,∀f,read k i f=read h i f

theorem Grows.refl (h : Storage) : Grows h h := ⟨fun _ m => m,fun _ _ _ => rfl⟩

theorem Grows.trans {h k l : Storage} (a : Grows h k) (b : Grows k l) : Grows h l :=
  ⟨fun _ m => b.1 (a.1 m),fun i m f => (b.2 i (a.1 m) f).trans (a.2 i m f)⟩

theorem Grows.read {h k i f w} (g : Grows h k) (r : read h i f=some w) : read k i f=some w :=
  (g.2 i (Finmap.mem_of_lookup_eq_some (fetch r).choose_spec.1) f).trans r

theorem Grows.sample {h k i p} (g : Grows h k) (r : Sample h i p) : Sample k i p := by
  obtain ⟨v,at_,x,y,d⟩ := r
  exact ⟨v,at_,g.read x,g.read y,g.read d⟩

theorem Grows.rows {h k : Storage} (g : Grows h k) {xs} (r : SampleRows h xs) : SampleRows k xs := by
  induction xs with
  | nil => trivial
  | cons z xs ih => exact ⟨g.sample r.1,g.read r.2.1,ih r.2.2⟩

theorem SampleRows.live {h : Storage} {xs} (r : SampleRows h xs) : ∀i∈xs.map Prod.fst,i∈h.keys := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    intro i m
    rcases List.mem_cons.mp m with rfl|mem
    · exact Finmap.mem_of_lookup_eq_some (fetch r.2.1).choose_spec.1
    · exact ih r.2.2 _ mem

theorem Grows.endpoint {h k : Storage} (g : Grows h k) {side c m addr}
    (e : EdgeEnd h side c m addr) : Nonempty (EdgeEnd k side c m addr) := by
  let r := e.attached
  refine ⟨⟨e.point,⟨g.read e.payload.1,base_copy e.payload.2 ?_⟩,e.publicId,g.read e.handle,
    ⟨r.room,r.book,r.record,g.read r.root,g.read r.ptr,g.read r.mark,g.read r.column,g.read r.owner,?_⟩⟩⟩
  · intro f _
    obtain ⟨_,live,_,_⟩ := e.payload.2
    exact g.2 _ (Finmap.mem_of_lookup_eq_some live) f
  · intro h
    obtain ⟨j,r⟩ := r.direct h
    exact ⟨j,g.read r⟩

theorem Grows.equation {h k addr cut} (g : Grows h k) (e : Equation h addr cut) : Equation k addr cut :=
  ⟨g.read e.slope,g.read e.intercept,g.read e.denom⟩

def pushSample (x y den : Reg) : Routine R F :=
  .seq 5 (allocate 183) ((.seq (store3 3 4 5 x y den) <|
    .seq (putField 183 7 156) (assign (.copy 183 156)) : Code).code 5)

/-- Charge the allocation and four field writes, including the previous
sample link. The old heap and all registers except the new head and the
allocation scratch register remain available to the next computation. -/
theorem push_sample (s : Mem) {pts base} (stack : SampleStack s pts base) {p} (v : RayScan.Homogeneous) (at_ : v.At p)
    (x y den : Reg) (nx : x≠183) (ny : y≠183) (nd : den≠183)
    (vx : s.reg x=.scalar v.x) (vy : s.reg y=.scalar v.y) (vd : s.reg den=.scalar v.d) :
    ∃ (t : Mem),(pushSample x y den).Runs s t 11 (s.size+1) ∧ t.size=s.size+1 ∧
      Nonempty (SampleStack t (p::pts) base) ∧ Grows s.heap t.heap ∧ ∀j : Reg,j≠156 → j≠183 → t.reg j=s.reg j := by
  let u := allocation s 183
  let i := fresh s
  have unused : i∉s.heap.keys := fresh_unused s
  have ptr : u.reg 183=.ptr i := by simp [u,i,allocation]
  have keys : u.heap.keys=insert i s.heap.keys := by simp [u,i,allocation,insertKeys]
  have live : i∈u.heap.keys := keys ▸ Finset.mem_insert_self ..
  have sz : u.size=s.size+1 := by rw [Store.size,keys,Finset.card_insert_of_notMem unused];rfl
  have saved (j : Reg) (off : j≠183) : u.reg j=s.reg j := Function.update_of_ne off ..
  have growth : Grows s.heap u.heap := by
    refine ⟨fun _ m => keys ▸ Finset.mem_insert_of_mem m,?_⟩
    intro j old f
    have ne : j≠i := fun e => unused (e ▸ old)
    simp only [u,i,allocation,FingerTree.Code.read,Finmap.lookup_insert_of_ne _ ne]
  obtain ⟨w,store,regs,kw,hx,hy,hd,frame⟩ := store_three u i ptr live 3 4 5 (by decide) (by decide) (by decide) x y den
  let z : Mem := {w with heap:=setField w.heap i 7 (w.reg 156)}
  let t := z.put 156 (.ptr i)
  have wp : w.reg 183=.ptr i := regs ▸ ptr
  have wl : i∈w.heap.keys := kw ▸ live
  have link : (putField 183 7 156 : Code).exec w=some z := putField_exec wp wl
  have advance : (assign (.copy 183 156) : Code).exec z=some t := by
    change some (z.put 156 (w.reg 183))=some (z.put 156 (.ptr i))
    rw [wp]
  let writes : Code := .seq (store3 3 4 5 x y den) (.seq (putField 183 7 156) (assign (.copy 183 156)))
  have ex : writes.exec u=some t := by simp only [writes,Script.exec,store,Option.bind_some,link,advance]
  have exec := Routine.seq_runs 5 (allocate_runs s 183) (writes.sound 5 ex).1
  have tk : t.heap.keys=u.heap.keys := (set_keys ..).trans kw
  have keep : Grows s.heap t.heap := by
    refine ⟨fun j old => tk ▸ growth.1 old,?_⟩
    intro j old f
    have ne : j≠i := fun e => unused (e ▸ old)
    exact (read_set_other _ _ _ _ _ _ (.inl ne)).trans ((frame _ _ (.inl ne)).trans (growth.2 _ old _))
  have newCoords : Sample t.heap i p := by
    refine ⟨v,at_,?_,?_,?_⟩
    · exact (read_set_other _ _ _ _ _ _ (.inr (by decide))).trans (hx.trans (congrArg some ((saved x nx).trans vx)))
    · exact (read_set_other _ _ _ _ _ _ (.inr (by decide))).trans (hy.trans (congrArg some ((saved y ny).trans vy)))
    · exact (read_set_other _ _ _ _ _ _ (.inr (by decide))).trans (hd.trans (congrArg some ((saved den nd).trans vd)))
  have previous : read t.heap i 7=some (sampleHead stack.rows) := (set_read wl ..).trans
    (by simpa only [and_self,ite_true] using congrArg some ((congrFun regs 156).trans ((saved 156 (by decide)).trans stack.top)))
  refine ⟨t,exec.mono (by rfl) (by rw [sz];simp),by simpa only [Store.size,tk] using sz,
    ⟨⟨(i,p)::stack.rows,by simp [stack.values],rfl,⟨newCoords,previous,keep.rows stack.stored⟩,
      List.nodup_cons.mpr ⟨fun mem => unused (stack.stored.live _ mem),stack.distinct⟩,fun _ m => keep.1 (stack.baseLive m),?_⟩⟩,keep,?_⟩
  · intro k mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact fun m => unused (stack.baseLive m)
    · exact stack.private_ k old
  · intro j a b
    exact (Function.update_of_ne a ..).trans ((congrFun regs j).trans (saved j b))

end DCH.Merger.Physical.PaperReplace.ClippedLookup
