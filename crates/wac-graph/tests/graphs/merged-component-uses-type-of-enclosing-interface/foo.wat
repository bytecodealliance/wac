(component
  (type (instance
    (type (record (field "x" u32)))
    (export "t" (type (eq 0)))
  ))
  (import "a:b/i" (instance (type 0)))
)
