module

public import DCH.Merger.Machine.ReplaceRoomState

/-! The source walks account for every stable handle, including hidden
vertices and coordinates owned by both sources. The indices below name
the physical rooms reached through field 7 of their public handles. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Rooms
open PointerMachine FingerTree.Code SourceSplice BridgeCode Capture SharedHandle SharedHandle.Creation SharedHandle.Alignment
open scoped Classical

theorem selected_coordinates (A B : List Cell) (p : Point) :
    p∈(selectedCells A B).map Cell.point ↔ p∈(A++B).map Cell.point := by
  simp only [selectedCells,List.map_append,List.mem_append,List.mem_map,List.mem_filter,decide_eq_true_eq]
  grind

theorem selected_nodup {m I dir l r A B es} (s : Ready m I dir l r A B es) :
    ((selectedCells A B).map Cell.point).Nodup := by
  have unique (d) : ((cells d A B).map Cell.point).Nodup := by
    have h := (List.pairwise_map (f:=Cell.point) (R:=fun x y : Point => x.1<y.1)).mpr (s.order d)
    exact h.imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  rw [selectedCells,List.map_append,List.nodup_append]
  refine ⟨unique false,((List.filter_sublist ..).map _).nodup (unique true),?_⟩
  intro p ma q mb same
  obtain ⟨c,hc,at_⟩ := List.mem_map.mp mb
  exact (of_decide_eq_true (List.mem_filter.mp hc).2) (at_ ▸ same ▸ ma)

theorem selected_length (A B : List Cell) : (selectedCells A B).length≤A.length+B.length := by
  unfold selectedCells;rw [List.length_append];exact Nat.add_le_add_left (List.length_filter_le ..) _

def Pair.addrs (p : Pair) := [p.outgoing,p.incoming]

theorem Installed.fresh_rows {h k rs} (i : Installed h k rs) :
    (rs.flatMap Pair.addrs).Nodup ∧ ∀ a∈rs.flatMap Pair.addrs,a∉h.keys := by
  induction i with
  | done => simp
  | @step h k rs p fresh _ ih =>
    have old : ∀ a∈rs.flatMap Pair.addrs,a∉insert p.incoming (insert p.outgoing h.keys) := p.keys h ▸ ih.2
    have noO : p.outgoing∉rs.flatMap Pair.addrs := fun m => old _ m (by simp)
    have noI : p.incoming∉rs.flatMap Pair.addrs := fun m => old _ m (by simp)
    constructor
    · simp [Pair.addrs,noO,noI,ih.1,fresh.apart]
    · intro a mem
      simp only [List.flatMap_cons,List.mem_append,Pair.addrs,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with (rfl|rfl)|m
      · exact fresh.out_
      · exact fresh.inc
      · exact fun yes => old _ m (by simp [yes])

theorem Installed.distinct {h k rs} (i : Installed h k rs) {p q : Pair} (hp : p∈rs) (hq : q∈rs)
    (a b : Bool) (same : p.room a=q.room b) : p=q ∧ a=b := by
  have nodup := i.fresh_rows.1
  have mem (p : Pair) (a : Bool) : p.room a∈p.addrs := by cases a <;> simp [Pair.room,Pair.addrs]
  clear i
  induction rs with
  | nil => contradiction
  | cons z zs ih =>
    have parts := List.nodup_append.mp (show (z.addrs++zs.flatMap Pair.addrs).Nodup from nodup)
    rcases List.mem_cons.mp hp with rfl|mp <;> rcases List.mem_cons.mp hq with rfl|mq
    · have ne : q.outgoing≠q.incoming := by simpa [Pair.addrs] using parts.1
      cases a <;> cases b <;> simp_all [Pair.room]
    · exact (parts.2.2 _ (mem _ a) _ (List.mem_flatMap.mpr ⟨_,mq,mem _ b⟩) same).elim
    · exact (parts.2.2 _ (mem _ b) _ (List.mem_flatMap.mpr ⟨_,mp,mem _ a⟩) same.symm).elim
    · exact ih mp mq parts.2.1

structure EmptyIndex (h : Storage) (loc : Point→ℕ) (A B : List Cell) (room : Point→Bool→ℕ) : Prop where
  slots : ∀ p∈(A++B).map Cell.point, Slots h (loc p) (room p) (fun _ => none)
  fields : ∀ p∈(A++B).map Cell.point, ∀ f : Fin 9,f≠3 → read h (room p true) f=some .nil
  incoming : ∀ p∈(A++B).map Cell.point,∀f : Fin 9,f=5 ∨ f=6 → read h (room p false) f=some .nil
  unique : ∀ p∈(A++B).map Cell.point, ∀ q∈(A++B).map Cell.point, ∀ a b,room p a=room q b → p=q ∧ a=b

/-- The root, shell, base and public-locator rows used by a represented
source table are all live. Room addresses allocated outside this set can
be carried through local splices and retired independently. -/
theorem footprint_live {m I dir l r A B es} (ready : Ready m I dir l r A B es) {i}
    (hi : i∈footprint dir l r A B es) : i∈m.heap.keys := by
  simp only [footprint,List.mem_cons,List.mem_append] at hi
  rcases hi with h|h|h|(sh|ba)|handle
  · exact Retained.root_live ready (by simp [h])
  · exact Retained.root_live ready (by simp [h])
  · exact Retained.root_live ready (by simp [h])
  · obtain ⟨c,mem,rfl⟩ := List.mem_map.mp sh;exact Retained.read_live (Retained.payload_old ready mem).1
  · obtain ⟨c,mem,rfl⟩ := List.mem_map.mp ba
    obtain ⟨_,lk,_,_⟩ := (Retained.payload_old ready mem).2;exact Finmap.mem_of_lookup_eq_some lk
  · obtain ⟨e,mem,rfl⟩ := List.mem_map.mp handle
    exact Retained.read_live (ready.refs e mem).2.2.1

def PrivateTable (h : Storage) (I : Inputs) (loc : Point→ℕ) (A B : List Cell) (room : Point→Bool→ℕ) : Prop :=
  ∃ dir l r es, ∃ regs : Fin 10→Word,Ready ⟨regs,h⟩ I dir l r A B es ∧
    (∀q∈(A++B).map Cell.point,locate es q=loc q) ∧ ∀q∈(A++B).map Cell.point,∀g,room q g∉footprint dir l r A B es

theorem installed_index {m I dir l r A B es} (s : Ready m I dir l r A B es) {k rs} (inst : Installed m.heap k rs)
    (names : rs.map Pair.handle=(selectedCells A B).map (fun c => locate es c.point)) :
    ∃ room,EmptyIndex k (locate es) A B room ∧ ∀ p∈(A++B).map Cell.point,∀ d,room p d∉m.heap.keys := by
  let coords := (A++B).map Cell.point
  have members (c) (hc : c∈selectedCells A B) : c.point∈coords := (selected_coordinates A B _).mp (List.mem_map_of_mem hc)
  have old (pair) (mem : pair∈rs) : pair.handle∈m.heap.keys := by
    have contains := names ▸ List.mem_map_of_mem (f:=Pair.handle) mem
    obtain ⟨c,hc,id⟩ := List.mem_map.mp contains
    obtain ⟨_,v⟩ := (s.indexed.refs _ (members c hc)).1
    exact id ▸ Retained.read_live v.primary
  have nd : (rs.map Pair.handle).Nodup := by
    rw [names]
    have u := (selected_nodup s).map_on (f:=locate es) (fun x hx y hy =>
      s.indexed.uniqueHandle x ((selected_coordinates ..).mp hx) y ((selected_coordinates ..).mp hy))
    simpa only [List.map_map,Function.comp_def] using u
  have pick (p : Point) (hp : p∈coords) : ∃ t∈rs,t.handle=locate es p := by
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp ((selected_coordinates A B p).mpr hp)
    have m : locate es p∈rs.map Pair.handle := by rw [names,←eq];exact List.mem_map_of_mem hc
    exact List.mem_map.mp m
  let item (p : Point) := if mem : p∈coords then (pick p mem).choose else (⟨0,0,0⟩ : Pair)
  have at_ (p : Point) (hp : p∈coords) : item p∈rs ∧ (item p).handle=locate es p := by simpa [item,hp] using (pick p hp).choose_spec
  let room (p : Point) := (item p).room
  have empty (p) (hp : p∈coords) := inst.empty nd old (at_ p hp).1
  refine ⟨room,⟨fun p hp => (at_ p hp).2 ▸ (empty p hp).1.slots,fun p hp => (empty p hp).1.blank,fun p hp => (empty p hp).1.incoming,?_⟩,?_⟩
  · intro p hp q hq a b eq
    obtain ⟨id,ab⟩ := inst.distinct (at_ p hp).1 (at_ q hq).1 a b eq
    exact ⟨s.indexed.uniqueHandle _ hp _ hq ((at_ p hp).2.symm.trans (id ▸ (at_ q hq).2)),ab⟩
  · intro p hp d;cases d;exact (empty p hp).2.2;exact (empty p hp).2.1

end DCH.Merger.Physical.PaperReplace.Rooms
