module

public import DCH.Merger.Machine.CreateGapGeometry
public import DCH.Merger.Machine.ReplaceResidentCreate

/-! Source records and the creation response packet survive the two
incidence writes in the permanent bridge rooms. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.GapCreate
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation SharedHandle.Alignment BridgeCode Capture
open scoped Classical

theorem ready_frame {m : Memory} {k : Storage} {I dir l r A B es} (s : Ready m I dir l r A B es)
    (same : ∀i∈footprint dir l r A B es,k.lookup i=m.heap.lookup i) : Ready ⟨m.regs,k⟩ I dir l r A B es := by
  have rd {i} (mem : i∈footprint dir l r A B es) (f) : read k i f=read m.heap i f := by simp [FingerTree.Code.read,same _ mem]
  have shell {c : Cell} (mem : c∈A++B) (f) := rd (i:=c.addr) (by simp only [footprint,List.mem_cons,List.mem_append];exact .inr (.inr (.inr (.inl (.inl (List.mem_map_of_mem mem)))))) f
  have base {c : Cell} (mem : c∈A++B) (was : Base m.heap c) : Base k c := by
    obtain ⟨row,lk,x,y⟩ := was
    exact ⟨row,(same _ (by simp only [footprint,List.mem_cons,List.mem_append];exact .inr (.inr (.inr (.inl (.inr (List.mem_map_of_mem mem))))))).trans lk,x,y⟩
  have root (d : Bool) (f) := rd (i:=headers l r d) (by cases d <;> simp [headers,footprint]) f
  have thread (d : Bool) : Thread k (headers l r d) (cells d A B) := by
    have was : Thread m.heap (headers l r d) (cells d A B) := by cases d;exact s.roots.leftSource;exact s.roots.rightSource
    have copy_ {i} (hi : i∈headers l r d::(cells d A B).map Cell.addr) (f) : read k i f=read m.heap i f := by
      rcases List.mem_cons.mp hi with eq|hit
      · exact eq ▸ root d f
      · obtain ⟨c,inc,rfl⟩ := List.mem_map.mp hit;exact shell (Retained.side_in inc) f
    have front := was.forward.copy fun _ hi => copy_ hi 1
    exact ⟨front,was.backward.copy (fun _ hi => copy_ (by simpa using hi) 8),was.unique,build_chain _ front.2 (fun c hc =>
      ⟨(shell (Retained.side_in hc) 0).trans (Chain.hasPayload was.cells hc).1,base (Retained.side_in hc) (Chain.hasPayload was.cells hc).2⟩)⟩
  have directory : Directory k dir (headers l r) := ⟨fun d => (rd (by simp [footprint]) _).trans (s.directory.header d),
    fun d => (root d _).trans (s.directory.parent d)⟩
  refine ⟨s.legal,⟨s.roots.current,directory.header false,directory.header true,thread false,thread true⟩,directory,
    s.left,s.right,s.shells,s.handles,s.points,s.side,?_,s.reserved,s.separate,s.privateHeaders⟩
  intro e he
  obtain ⟨⟨b,v⟩,bk,parent,mark⟩ := s.refs e he
  have hand (f) := rd (i:=e.addr) (by simp [footprint,List.mem_map_of_mem (f:=Item.addr) he]) f
  have member {d c} (oc : e.group.owners.atSide d=some c) : c∈A++B := by
    have hi : c∈(if d then B else A) := s.side d ▸ List.mem_filterMap.mpr ⟨e,he,oc⟩
    exact Retained.side_in hi
  refine ⟨⟨b,⟨⟨(hand _).trans v.primary,fun d => (hand _).trans (v.shell d)⟩,v.owned,?_⟩⟩,
    fun d c oc => (shell (member oc) _).trans (bk d c oc),(hand _).trans parent,(hand _).trans mark⟩
  intro d c oc
  obtain ⟨p,addr,payload⟩ := v.rows d c oc
  exact ⟨p,(shell (member oc) _).trans addr,base (member oc) payload⟩

def fields (r : Data) (i : ℕ) : List Edit := [⟨some i,0,.ptr r.facing.addr⟩,⟨some i,1,.ptr r.other.addr⟩,⟨some i,2,.ptr r.contact.addr⟩]

theorem paint_mirror {base h ids} (al : Publish.Allocated base h ids) (v : Data) (i : ℕ) (live : i∈base.keys) :
    Publish.Allocated (v.paint base i) (v.paint h i) ids ∧ ∀a∈ids,(v.paint h i).lookup a=h.lookup a := by
  apply mirror_list al (fields v i)
  intro e mem a ha
  simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> exact Option.mem_some_iff.mp ha ▸ live

theorem paint_outside (v : Data) (h : Storage) (i a : ℕ) (off : a≠i) : (v.paint h i).lookup a=h.lookup a := by
  have away (f : Fin 9) (w : Word) (k : Storage) : (setField k i f w).lookup a=k.lookup a :=
    Edit.outside ⟨some i,f,w⟩ k a (by simpa using off.symm)
  simp only [Data.paint,away]

end DCH.Merger.Physical.PaperReplace.GapCreate
