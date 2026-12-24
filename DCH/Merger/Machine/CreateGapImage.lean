module

public import DCH.Merger.Machine.CreateGapFrame
public import DCH.Merger.Machine.SeparatedArchive

/-! Reclaiming the returned packet leaves all mixed incidences, public
neighbors, source records and unused equality slots represented on the
same permanent heap. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.GapCreate
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation SharedHandle.Alignment BridgeCode Capture
open scoped Classical

structure Image (h : Storage) (I : Inputs) (A B : List Cell) (loc : Point→ℕ) (room : Point→Bool→ℕ) : Prop where
  public_ : EntryImage h I loc (fun d => cells d A B)
  private_ : Rooms.PrivateTable h I loc A B room
  archive : SeparatedArchive I (fun d => cells d A B) h loc room
  unique : ∀p∈(A++B).map Cell.point,∀q∈(A++B).map Cell.point,∀f g,room p f=room q g → p=q ∧ f=g
  hidden : ∀q∈I.points,q∉I.visible → read h (loc q) 5=some .nil
  equalities : ∀p∈(A++B).map Cell.point,∀f : Fin 9,f∈[4,5,6,7] → read h (room p true) f=some .nil

theorem back_of_ready {m : Memory} {I dir l r A B es} {loc : Point→ℕ} (ready : Ready m I dir l r A B es)
    (agree : ∀q∈(A++B).map Cell.point,locate es q=loc q) {g c} (mem : c∈cells g A B) :
    read m.heap c.addr 2=some (.ptr (loc c.point)) := by
  obtain ⟨e,he,oc,_,name⟩ := ready.members mem
  rw [←agree _ (List.mem_map_of_mem (Retained.side_in mem)),name]
  exact (ready.refs e he).2.1 g c oc

theorem blank_image {s h I A B loc room ids} (p : ResidentPacket s h I A B loc room ids)
    (empty : A=[] ∨ B=[]) : Image h I A B loc room := by
  obtain ⟨dir,l,r,es,regs,ready,agree,_⟩ := p.table
  obtain ⟨d,off⟩ : ∃d,I.side d=[] := empty.elim (fun eq => ⟨false,by simp [←ready.left,Inputs.side,eq]⟩)
    (fun eq => ⟨true,by simp [←ready.right,Inputs.side,eq]⟩)
  refine ⟨p.image,p.table,.empty (noMixed_of_empty off) (fun _ _ mem => p.rooms.slots _ (List.mem_map_of_mem (Retained.side_in mem))),p.rooms.unique,p.hidden,?_⟩
  intro q m f idx;exact p.rooms.fields q m f (by simp only [List.mem_cons,List.not_mem_nil,or_false] at idx;rcases idx with rfl|rfl|rfl|rfl <;> decide)

def Ends.heap {I xs g} (e : Ends I xs g) (h : Storage) (room : Point→Bool→ℕ) :=
  (Data.mk e.first e.last e.left).paint ((Data.mk e.last e.first e.right).paint h (room e.left.point true)) (room e.right.point false)

theorem painted_image {s h I A B loc room ids g} (p : ResidentPacket s h I A B loc room ids)
    (e : Ends I (fun d => cells d A B) g) (gp : GeneralPosition I.points) (ex : exclusive I) :
    Image (e.heap h room) I A B loc room := by
  obtain ⟨dir,l,r,es,regs,ready,agree,priv⟩ := p.table
  let x := room e.left.point true
  let y := room e.right.point false
  let out : Data := ⟨e.last,e.first,e.right⟩
  let inc : Data := ⟨e.first,e.last,e.left⟩
  let k := e.heap h room
  have lmem := List.mem_map_of_mem (f:=Cell.point) (Retained.side_in e.leftMem)
  have rmem := List.mem_map_of_mem (f:=Cell.point) (Retained.side_in e.rightMem)
  have left := p.rooms.slots _ lmem
  have right := p.rooms.slots _ rmem
  have xl : x∈h.keys := ((left.room (loc:=loc) (room:=room) rfl rfl).resident true)
  have yl : y∈h.keys := ((right.room (loc:=loc) (room:=room) rfl rfl).resident false)
  have y' : y∈(out.paint h x).keys := by simpa only [Data.paint_keys] using yl
  have apart : x≠y := fun eq => Bool.noConfusion (p.rooms.unique _ lmem _ rmem true false eq).2
  have same {i} (mem : i∈footprint dir l r A B es) : k.lookup i=h.lookup i :=
    (paint_outside inc _ y i (fun eq => priv _ rmem false (eq ▸ mem : y∈_))).trans
    (paint_outside out _ x i (fun eq => priv _ lmem true (eq ▸ mem : x∈_)))
  have frame_ (i) (f : Fin 9) (safe : f≠0 ∧ f≠1 ∧ f≠2) : read k i f=read h i f :=
    (inc.paint_frame y' (.inr safe)).trans (out.paint_frame xl (.inr safe))
  have keys : k.keys=h.keys := (inc.paint_keys ..).trans (out.paint_keys ..)
  have rr := ready_frame ready (fun _ mem => same mem)
  have handle {q} (m : q∈(A++B).map Cell.point) : loc q∈footprint dir l r A B es := by
    obtain ⟨item,mi,_,eq⟩ := ready.item m
    rw [←agree q m,←eq]
    simp [footprint,List.mem_map_of_mem (f:=Item.addr) mi]
  have seen {q} (hi : q∈I.visible) : q∈(A++B).map Cell.point := by
    simpa [Inputs.points,←ready.left,←ready.right] using upperVertices_subset _ (mem_upperChain.mp hi)
  have pub {i} (hi : i∈I.visible.map loc) (f) : read k i f=read h i f := by
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp hi;simp [FingerTree.Code.read,same (handle (seen m))]
  have orig := p.image
  have src := sources_of_ready rr
  have sources : SourceLinks k I loc (fun d => cells d A B) :=
    ⟨src.points,fun d c m => agree _ (List.mem_map_of_mem (Retained.side_in m)) ▸ src.owner d c m,src.adjacent⟩
  have image : EntryImage k I loc (fun d => cells d A B) :=
    ⟨sources,⟨orig.neighbors.forward.copy (fun _ m => pub m 6),orig.neighbors.backward.copy (fun _ m => pub (by simpa using m) 1)⟩,
      fun q m => by obtain ⟨b,read_,ext⟩ := orig.bridges q m;exact ⟨b,(frame_ _ _ (by decide)).trans read_,ext⟩,
      dir,l,r,es,regs,rr,agree⟩
  have hit := out.paint_hit xl
  have leftStored : (out.atRow x).Stored k := ⟨(inc.paint_frame y' (.inl apart)).trans hit.edit,
    (inc.paint_frame y' (.inl apart)).trans hit.keep,(inc.paint_frame y' (.inl apart)).trans hit.target⟩
  have atlas := e.rows.stored rr.side_points rr.legal gp ex e.gap (h:=k) (loc:=loc) (room:=room)
  refine ⟨image,⟨dir,l,r,es,regs,rr,agree,priv⟩,.pair e.gap e.rows (atlas ?_ (fun _ _ m => back_of_ready rr agree m) ?_ leftStored (inc.paint_hit y')).slots,
    p.rooms.unique,fun q m miss => (frame_ _ _ (by decide)).trans (p.hidden q m miss),?_⟩
  · intro d c m
    have old := (p.rooms.slots _ (List.mem_map_of_mem (Retained.side_in m))).room (loc:=loc) (room:=room) rfl rfl
    exact ⟨(frame_ _ _ (by decide)).trans old.first,(frame_ _ _ (by decide)).trans old.second,fun f => keys ▸ old.resident f⟩
  · intro d c m f no
    have cm := List.mem_map_of_mem (f:=Cell.point) (Retained.side_in m)
    have sx : room c.point f≠x := by
      intro eq;obtain ⟨a,b⟩ := p.rooms.unique _ cm _ lmem f true eq;exact no (by simpa [b] using a)
    have sy : room c.point f≠y := by
      intro eq;obtain ⟨a,b⟩ := p.rooms.unique _ cm _ rmem f false eq;exact no (by simpa [b] using a)
    exact (inc.paint_frame y' (.inl sy)).trans ((out.paint_frame xl (.inl sx)).trans ((p.rooms.slots _ cm).empty f rfl))
  · intro q m f idx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at idx
    rcases idx with rfl|rfl|rfl|rfl <;> exact (frame_ _ _ (by decide)).trans (p.rooms.fields _ m _ (by decide))

end DCH.Merger.Physical.PaperReplace.GapCreate
